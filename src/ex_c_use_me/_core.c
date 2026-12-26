/* ex_c_use_me - C core. Copyright (c) 2026 aertsimon90. MIT License. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ===== 4096-bit signed integer (two's complement, 128 x 32-bit limbs) ===== */
#define NL 256 /* capacity: 8192 bits */
typedef struct { uint32_t w[NL]; } Big;
static int W = NL; /* active limbs: 2..NL; guarded by the GIL */

static int big_neg_p(const Big *a) { return (int)(a->w[W - 1] >> 31); }

static int used(const uint32_t *w, int n) {
    while (n > 0 && !w[n - 1]) n--;
    return n;
}

static int big_is_zero(const Big *a) { return used(a->w, W) == 0; }

static void big_set_u(Big *a, uint32_t v) {
    memset(a, 0, sizeof *a);
    a->w[0] = v;
}

static void raw_negate(Big *a) {
    uint64_t c = 1;
    for (int i = 0; i < W; i++) {
        c += (uint32_t)~a->w[i];
        a->w[i] = (uint32_t)c;
        c >>= 32;
    }
}

/* |a| as unsigned (the minimum value maps to 2^4095, which is correct) */
static void big_mag(const Big *a, Big *m) {
    *m = *a;
    if (big_neg_p(a)) raw_negate(m);
}

/* magnitude + sign -> signed; returns -1 on overflow */
static int big_from_mag(Big *r, const uint32_t *m, int n, int neg) {
    n = used(m, n);
    if (n > W) return -1;
    memset(r, 0, sizeof *r);
    memcpy(r->w, m, (size_t)n * 4);
    if (neg) raw_negate(r);
    if (n && big_neg_p(r) != neg) return -1;
    return 0;
}

static int big_add(const Big *a, const Big *b, Big *r, int subtract) {
    int sa = big_neg_p(a), sb = big_neg_p(b) ^ subtract;
    uint64_t c = (uint64_t)subtract;
    Big t;
    for (int i = 0; i < W; i++) {
        c += (uint64_t)a->w[i] + (subtract ? (uint32_t)~b->w[i] : b->w[i]);
        t.w[i] = (uint32_t)c;
        c >>= 32;
    }
    *r = t;
    return (sa == sb && big_neg_p(&t) != sa) ? -1 : 0;
}

static void mag_mul(const Big *a, const Big *b, uint32_t t[2 * NL]) {
    int na = used(a->w, W), nb = used(b->w, W);
    memset(t, 0, 2 * W * 4);
    for (int i = 0; i < na; i++) {
        uint64_t c = 0;
        for (int j = 0; j < nb; j++) {
            c += (uint64_t)a->w[i] * b->w[j] + t[i + j];
            t[i + j] = (uint32_t)c;
            c >>= 32;
        }
        t[i + nb] = (uint32_t)c;
    }
}

static int big_mul(const Big *a, const Big *b, Big *r) {
    int neg = big_neg_p(a) ^ big_neg_p(b);
    Big ma, mb;
    uint32_t t[2 * NL];
    big_mag(a, &ma);
    big_mag(b, &mb);
    mag_mul(&ma, &mb, t);
    return big_from_mag(r, t, 2 * W, neg);
}

static int bitlen(const uint32_t *w, int n) {
    n = used(w, n);
    if (!n) return 0;
    uint32_t top = w[n - 1];
    int bits = (n - 1) * 32;
    while (top) { bits++; top >>= 1; }
    return bits;
}

/* unsigned division: a (na <= 2*W limbs) / b (nonzero). q may be NULL. */
static void mag_divmod(const uint32_t *a, int na, const Big *b,
                       uint32_t *q, Big *rem) {
    int nb = used(b->w, W);
    int la = bitlen(a, na), lb = bitlen(b->w, W);
    uint32_t r[NL + 1];
    memset(r, 0, sizeof r);
    if (q) memset(q, 0, (size_t)na * 4);
    /* preload the top (lb - 1) bits: they can never reach the divisor */
    int steps = la >= lb ? la - lb + 1 : 0;
    for (int i = la - 1; i >= steps; i--) {
        int k = i - steps;
        r[k / 32] |= ((a[i / 32] >> (i % 32)) & 1u) << (k % 32);
    }
    for (int i = steps - 1; i >= 0; i--) {
        uint32_t carry = (a[i / 32] >> (i % 32)) & 1u;
        for (int k = 0; k <= nb; k++) {
            uint32_t next = r[k] >> 31;
            r[k] = (r[k] << 1) | carry;
            carry = next;
        }
        int ge = 1;
        for (int k = nb; k >= 0; k--) {
            uint32_t d = k < nb ? b->w[k] : 0;
            if (r[k] != d) { ge = r[k] > d; break; }
        }
        if (ge) {
            uint64_t borrow = 0;
            for (int k = 0; k <= nb; k++) {
                uint64_t d = (uint64_t)r[k] - (k < nb ? b->w[k] : 0) - borrow;
                r[k] = (uint32_t)d;
                borrow = (d >> 32) & 1u;
            }
            if (q) q[i / 32] |= 1u << (i % 32);
        }
    }
    memset(rem, 0, sizeof *rem);
    memcpy(rem->w, r, (size_t)nb * 4);
}

/* C semantics: quotient truncates toward zero. b must be nonzero. */
static int big_divmod(const Big *a, const Big *b, Big *q, Big *r) {
    int sa = big_neg_p(a), sb = big_neg_p(b);
    Big ma, mb, mq, mr;
    big_mag(a, &ma);
    big_mag(b, &mb);
    mag_divmod(ma.w, W, &mb, mq.w, &mr);
    if (q && big_from_mag(q, mq.w, W, sa ^ sb)) return -1;
    if (r && big_from_mag(r, mr.w, W, sa)) return -1;
    return 0;
}

static int big_cmp(const Big *a, const Big *b) {
    int sa = big_neg_p(a), sb = big_neg_p(b);
    if (sa != sb) return sa ? -1 : 1;
    for (int i = W - 1; i >= 0; i--)
        if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}

static void big_shr(const Big *a, int s, Big *r) {
    uint32_t fill = big_neg_p(a) ? 0xFFFFFFFFu : 0;
    int limbs = s / 32, bits = s % 32;
    Big t;
    for (int i = 0; i < W; i++) {
        uint32_t lo = i + limbs < W ? a->w[i + limbs] : fill;
        uint32_t hi = i + limbs + 1 < W ? a->w[i + limbs + 1] : fill;
        t.w[i] = bits ? (lo >> bits) | (hi << (32 - bits)) : lo;
    }
    *r = t;
}

static int big_shl(const Big *a, int s, Big *r) {
    int limbs = s / 32, bits = s % 32;
    Big t, back;
    for (int i = 0; i < W; i++) {
        uint32_t lo = i >= limbs ? a->w[i - limbs] : 0;
        uint32_t prev = i >= limbs + 1 ? a->w[i - limbs - 1] : 0;
        t.w[i] = bits ? (lo << bits) | (prev >> (32 - bits)) : lo;
    }
    big_shr(&t, s, &back);
    int lost = memcmp(&back, a, (size_t)W * 4) != 0;
    *r = t;
    return lost ? -1 : 0;
}

static double big_to_double(const Big *a) {
    Big m;
    big_mag(a, &m);
    double d = 0;
    for (int i = used(m.w, W) - 1; i >= 0; i--) d = d * 4294967296.0 + m.w[i];
    return big_neg_p(a) ? -d : d;
}

static int big_from_double(double d, Big *r) {
    if (!(fabs(d) < ldexp(1.0, W * 32 - 1))) return -1;
    d = d < 0 ? ceil(d) : floor(d);
    int e;
    double m = frexp(fabs(d), &e);
    uint64_t mant = (uint64_t)ldexp(m, 53);
    Big t;
    memset(&t, 0, sizeof t);
    t.w[0] = (uint32_t)mant;
    t.w[1] = (uint32_t)(mant >> 32);
    if (e > 53) big_shl(&t, e - 53, &t);
    else big_shr(&t, 53 - e, &t);
    if (d < 0) raw_negate(&t);
    *r = t;
    return 0;
}

/* ===== values, lexer, parser ===== */
typedef struct { int is_f; double f; Big i; } Val;
enum { TY_INT, TY_FLT, TY_AUTO };
enum { N_LIT, N_VAR, N_BIN, N_UN, N_AND, N_OR, N_COND, N_ASSIGN, N_INCDEC, N_CALL,
       N_CAST, N_DECL, N_EXPR, N_BLOCK, N_IF, N_LOOP, N_DO, N_BREAK, N_CONT,
       N_RET, N_EMPTY };
#define MAX_VARS 256
#define MAX_DEPTH 150
#define OP2(a, b) ((a) | ((b) << 8))
#define OP3(a, b, c) (OP2(a, b) | ((c) << 16))

typedef struct Node {
    int kind, op, slot, type, height, nargs;
    struct Node *a, *b, *c, *d, *next, *all;
    Val *lit;
} Node;

typedef struct { char name[64]; int type, depth, visible, top; Val v; } Var;

typedef struct {
    const char *src, *p, *start;
    int tk, op, len, depth, scope, loops, nvars;
    Node *nodes;
    Var *vars;
    Val num, ret;
    unsigned long long steps, max_steps;
} Ctx;

enum { T_END, T_NUM, T_ID, T_PUNCT };
static PyObject *CError;

static int fail_at(Ctx *c, const char *msg) {
    int line = 1;
    for (const char *s = c->src; s < c->start; s++) line += *s == '\n';
    PyErr_Format(CError, "line %d: %s", line, msg);
    return -1;
}

static int is_alpha(char ch) {
    return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch == '_';
}
static int is_digit(char ch) { return ch >= '0' && ch <= '9'; }
static int hexval(char ch) {
    if (is_digit(ch)) return ch - '0';
    if (ch >= 'a' && ch <= 'f') return ch - 'a' + 10;
    if (ch >= 'A' && ch <= 'F') return ch - 'A' + 10;
    return 99;
}

static int lex_number(Ctx *c) {
    const char *p = c->p;
    int base = 10;
    if (*p == '0' && (p[1] == 'x' || p[1] == 'X')) { base = 16; p += 2; }
    else if (*p == '0' && (p[1] == 'b' || p[1] == 'B')) { base = 2; p += 2; }
    else {
        const char *q = p;
        while (is_digit(*q)) q++;
        if (*q == '.' || *q == 'e' || *q == 'E') {
            char *end;
            c->num.is_f = 1;
            c->num.f = PyOS_string_to_double(p, &end, NULL);
            if (PyErr_Occurred()) {
                /* "1.5f" style: PyOS needs an end pointer, so this is real junk */
                PyErr_Clear();
                return fail_at(c, "bad number");
            }
            p = end;
            goto suffix;
        }
        if (*p == '0' && is_digit(p[1])) base = 8;
    }
    {
        Big v, b, d;
        int any = 0;
        big_set_u(&v, 0);
        big_set_u(&b, (uint32_t)base);
        for (; hexval(*p) < base; p++, any = 1) {
            big_set_u(&d, (uint32_t)hexval(*p));
            if (big_mul(&v, &b, &v) || big_add(&v, &d, &v, 0))
                return fail_at(c, "integer literal exceeds 8192 bits");
        }
        if (!any) return fail_at(c, "bad number");
        c->num.is_f = 0;
        c->num.i = v;
    }
suffix:
    while (*p && strchr("uUlLfF", *p)) p++;
    if (is_alpha(*p) || is_digit(*p)) return fail_at(c, "bad number");
    c->p = p;
    c->tk = T_NUM;
    return 0;
}

static int next_tok(Ctx *c) {
    static const char *ops[] = {"<<=", ">>=", "++", "--", "+=", "-=", "*=", "/=", "%=",
        "&=", "|=", "^=", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>"};
    for (;;) {
        while (*c->p && strchr(" \t\r\n\f\v", *c->p)) c->p++;
        if (c->p[0] == '/' && c->p[1] == '/') {
            while (*c->p && *c->p != '\n') c->p++;
        } else if (c->p[0] == '/' && c->p[1] == '*') {
            const char *e = strstr(c->p + 2, "*/");
            c->start = c->p;
            if (!e) return fail_at(c, "unterminated comment");
            c->p = e + 2;
        } else break;
    }
    c->start = c->p;
    c->op = 0;
    c->len = 0;
    if (!*c->p) { c->tk = T_END; return 0; }
    if (is_digit(*c->p) || (*c->p == '.' && is_digit(c->p[1]))) return lex_number(c);
    if (is_alpha(*c->p)) {
        while (is_alpha(*c->p) || is_digit(*c->p)) c->p++;
        c->len = (int)(c->p - c->start);
        c->tk = T_ID;
        if (c->len > 63) return fail_at(c, "identifier too long");
        return 0;
    }
    c->tk = T_PUNCT;
    for (size_t i = 0; i < sizeof ops / sizeof *ops; i++) {
        size_t n = strlen(ops[i]);
        if (!strncmp(c->p, ops[i], n)) {
            for (size_t k = 0; k < n; k++) c->op |= ops[i][k] << (8 * k);
            c->p += n;
            return 0;
        }
    }
    if (!strchr("+-*/%<>=!~&|^?:;,(){}", *c->p)) return fail_at(c, "unexpected character");
    c->op = *c->p++;
    return 0;
}

static int is_word(Ctx *c, const char *w) {
    return c->tk == T_ID && (int)strlen(w) == c->len && !memcmp(c->start, w, (size_t)c->len);
}
static int is_op(Ctx *c, int op) { return c->tk == T_PUNCT && c->op == op; }
static int expect(Ctx *c, int op, const char *msg) {
    if (!is_op(c, op)) return fail_at(c, msg);
    return next_tok(c);
}

/* returns TY_* and consumes a type name; -1 if not a type; -2 on error */
static int parse_type(Ctx *c) {
    static const char *ints[] = {"int", "long", "short", "signed", "bigint"};
    int t = -1;
    for (;;) {
        int found = -1;
        for (int i = 0; i < 5; i++) if (is_word(c, ints[i])) found = TY_INT;
        if (is_word(c, "double") || is_word(c, "float")) found = TY_FLT;
        if (is_word(c, "auto")) found = TY_AUTO;
        if (is_word(c, "const")) { if (next_tok(c)) return -2; continue; }
        if (found < 0) return t;
        if (found == TY_FLT || t < 0) t = found;
        if (next_tok(c)) return -2;
    }
}

static Node *mk(Ctx *c, int kind, int op, Node *a, Node *b, Node *d) {
    Node *n = PyMem_Calloc(1, sizeof *n);
    if (!n) { PyErr_NoMemory(); return NULL; }
    n->all = c->nodes;
    c->nodes = n;
    n->kind = kind;
    n->op = op;
    n->a = a; n->b = b; n->c = d;
    Node *kids[3] = {a, b, d};
    n->height = 1;
    for (int i = 0; i < 3; i++)
        if (kids[i] && kids[i]->height >= n->height) n->height = kids[i]->height + 1;
    if (n->height > MAX_DEPTH) { fail_at(c, "expression too deeply nested"); return NULL; }
    return n;
}

static Node *mk_lit(Ctx *c, const Val *v) {
    Node *n = mk(c, N_LIT, 0, NULL, NULL, NULL);
    if (!n) return NULL;
    n->lit = PyMem_Malloc(sizeof *v);
    if (!n->lit) { PyErr_NoMemory(); return NULL; }
    *n->lit = *v;
    return n;
}

static int find_var(Ctx *c, const char *s, int len) {
    for (int i = c->nvars - 1; i >= 0; i--)
        if (c->vars[i].visible && (int)strlen(c->vars[i].name) == len &&
            !memcmp(c->vars[i].name, s, (size_t)len)) return i;
    return -1;
}

static int add_var(Ctx *c, const char *s, int len, int type) {
    static const char *reserved[] = {"if", "else", "for", "while", "do", "break",
        "continue", "return", "int", "long", "short", "signed", "bigint", "double",
        "float", "auto", "const"};
    for (size_t i = 0; i < sizeof reserved / sizeof *reserved; i++)
        if ((int)strlen(reserved[i]) == len && !memcmp(reserved[i], s, (size_t)len))
            return fail_at(c, "reserved word used as a name");
    int old = find_var(c, s, len);
    if (old >= 0 && c->vars[old].depth == c->scope) return fail_at(c, "variable redeclared");
    if (c->nvars >= MAX_VARS) return fail_at(c, "too many variables");
    Var *v = &c->vars[c->nvars];
    memset(v, 0, sizeof *v);
    memcpy(v->name, s, (size_t)len);
    v->type = type;
    v->depth = c->scope;
    v->visible = 1;
    v->top = c->scope == 0;
    return c->nvars++;
}

static void leave_scope(Ctx *c) {
    for (int i = 0; i < c->nvars; i++)
        if (c->vars[i].depth == c->scope) c->vars[i].visible = 0;
    c->scope--;
}

static Node *parse_assign(Ctx *c);
static Node *parse_unary(Ctx *c);

static Node *parse_primary(Ctx *c) {
    if (c->tk == T_NUM) {
        Node *n = mk_lit(c, &c->num);
        return n && !next_tok(c) ? n : NULL;
    }
    if (c->tk == T_ID) {
        const char *s = c->start;
        int len = c->len;
        if (next_tok(c)) return NULL;
        if (is_op(c, '(')) {
            Node *args[3] = {0};
            int na = 0;
            if (next_tok(c)) return NULL;
            while (!is_op(c, ')')) {
                if (na == 3) { fail_at(c, "too many arguments"); return NULL; }
                if (!(args[na++] = parse_assign(c))) return NULL;
                if (!is_op(c, ',')) break;
                if (next_tok(c)) return NULL;
            }
            if (expect(c, ')', "expected ')'")) return NULL;
            static const char *fn[] = {"abs", "sqrt", "isqrt", "pow", "powmod", "gcd", "min",
                "max", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "exp", "log",
                "log2", "log10", "floor", "ceil", "round", "fabs"};
            static const int argc[] = {1,1,1,2,3,2,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1};
            for (int i = 0; i < 23; i++) {
                if ((int)strlen(fn[i]) != len || memcmp(fn[i], s, (size_t)len)) continue;
                if (na != argc[i]) { fail_at(c, "wrong number of arguments"); return NULL; }
                Node *n = mk(c, N_CALL, i, args[0], args[1], args[2]);
                if (n) n->nargs = na;
                return n;
            }
            fail_at(c, "unknown function");
            return NULL;
        }
        int slot = find_var(c, s, len);
        if (slot < 0) {
            PyErr_Format(CError, "undefined variable '%.*s'", len, s);
            return NULL;
        }
        Node *n = mk(c, N_VAR, 0, NULL, NULL, NULL);
        if (n) n->slot = slot;
        return n;
    }
    if (is_op(c, '(')) {
        if (next_tok(c)) return NULL;
        int t = parse_type(c);
        if (t == -2) return NULL;
        if (t >= 0) {
            if (expect(c, ')', "expected ')' after cast")) return NULL;
            Node *x = parse_unary(c);
            return x ? mk(c, N_CAST, t, x, NULL, NULL) : NULL;
        }
        Node *e = parse_assign(c);
        if (!e || expect(c, ')', "expected ')'")) return NULL;
        return e;
    }
    fail_at(c, "expected an expression");
    return NULL;
}

static Node *parse_unary_inner(Ctx *c) {
    int op = c->tk == T_PUNCT ? c->op : 0;
    if (op == '-' || op == '+' || op == '!' || op == '~') {
        if (next_tok(c)) return NULL;
        Node *x = parse_unary(c);
        return x ? mk(c, N_UN, op, x, NULL, NULL) : NULL;
    }
    if (op == OP2('+', '+') || op == OP2('-', '-')) {
        if (next_tok(c)) return NULL;
        Node *x = parse_unary(c);
        if (!x) return NULL;
        if (x->kind != N_VAR) { fail_at(c, "++/-- needs a variable"); return NULL; }
        Node *n = mk(c, N_INCDEC, op & 0xFF, x, NULL, NULL);
        if (n) n->type = 1; /* prefix */
        return n;
    }
    Node *e = parse_primary(c);
    while (e && (is_op(c, OP2('+', '+')) || is_op(c, OP2('-', '-')))) {
        if (e->kind != N_VAR) { fail_at(c, "++/-- needs a variable"); return NULL; }
        e = mk(c, N_INCDEC, c->op & 0xFF, e, NULL, NULL);
        if (next_tok(c)) return NULL;
    }
    return e;
}

static Node *parse_unary(Ctx *c) {
    if (++c->depth > MAX_DEPTH) { fail_at(c, "expression too deeply nested"); return NULL; }
    Node *n = parse_unary_inner(c);
    c->depth--;
    return n;
}

static int prec(int op) {
    switch (op) {
    case OP2('|', '|'): return 1;
    case OP2('&', '&'): return 2;
    case '|': return 3;
    case '^': return 4;
    case '&': return 5;
    case OP2('=', '='): case OP2('!', '='): return 6;
    case '<': case '>': case OP2('<', '='): case OP2('>', '='): return 7;
    case OP2('<', '<'): case OP2('>', '>'): return 8;
    case '+': case '-': return 9;
    case '*': case '/': case '%': return 10;
    default: return 0;
    }
}

static Node *parse_binary(Ctx *c, int min) {
    Node *l = parse_unary(c);
    while (l && c->tk == T_PUNCT && prec(c->op) >= min) {
        int op = c->op;
        if (next_tok(c)) return NULL;
        Node *r = parse_binary(c, prec(op) + 1);
        if (!r) return NULL;
        int kind = op == OP2('&', '&') ? N_AND : op == OP2('|', '|') ? N_OR : N_BIN;
        l = mk(c, kind, op, l, r, NULL);
    }
    return l;
}

static int compound_base(int op) {
    if (op == OP3('<', '<', '=')) return OP2('<', '<');
    if (op == OP3('>', '>', '=')) return OP2('>', '>');
    if ((op >> 8) == '=' && strchr("+-*/%&|^", op & 0xFF)) return op & 0xFF;
    return 0;
}

static Node *parse_assign_inner(Ctx *c) {
    Node *l = parse_binary(c, 1);
    if (!l || c->tk != T_PUNCT) return l;
    if (c->op == '?') {
        if (next_tok(c)) return NULL;
        Node *a = parse_assign(c);
        if (!a || expect(c, ':', "expected ':'")) return NULL;
        Node *b = parse_assign(c);
        return b ? mk(c, N_COND, 0, l, a, b) : NULL;
    }
    int base = compound_base(c->op);
    if (c->op == '=' || base) {
        if (l->kind != N_VAR) { fail_at(c, "cannot assign to this"); return NULL; }
        if (next_tok(c)) return NULL;
        Node *r = parse_assign(c);
        return r ? mk(c, N_ASSIGN, base, l, r, NULL) : NULL;
    }
    return l;
}

static Node *parse_assign(Ctx *c) {
    if (++c->depth > MAX_DEPTH) { fail_at(c, "expression too deeply nested"); return NULL; }
    Node *n = parse_assign_inner(c);
    c->depth--;
    return n;
}

static Node *parse_stmt(Ctx *c);

/* "int a = 1, b;" after the type has been consumed */
static Node *parse_decl(Ctx *c, int type) {
    Node *head = NULL, **tail = &head;
    for (;;) {
        if (c->tk != T_ID) { fail_at(c, "expected a variable name"); return NULL; }
        const char *s = c->start;
        int len = c->len;
        if (next_tok(c)) return NULL;
        Node *init = NULL;
        if (is_op(c, '=')) {
            if (next_tok(c) || !(init = parse_assign(c))) return NULL;
        }
        int slot = add_var(c, s, len, type);
        if (slot < 0) return NULL;
        Node *d = mk(c, N_DECL, 0, init, NULL, NULL);
        if (!d) return NULL;
        d->slot = slot;
        *tail = d;
        tail = &d->next;
        if (!is_op(c, ',')) break;
        if (next_tok(c)) return NULL;
    }
    if (expect(c, ';', "expected ';'")) return NULL;
    if (!head->next) return head;
    Node *g = mk(c, N_BLOCK, 0, NULL, NULL, NULL);
    if (g) g->d = head;
    return g;
}

static Node *paren_expr(Ctx *c) {
    if (expect(c, '(', "expected '('")) return NULL;
    Node *e = parse_assign(c);
    if (!e || expect(c, ')', "expected ')'")) return NULL;
    return e;
}

static Node *parse_for(Ctx *c) {
    Node *init = NULL, *cond = NULL, *step = NULL, *body;
    if (expect(c, '(', "expected '('")) return NULL;
    c->scope++;
    int t = parse_type(c);
    if (t == -2) return NULL;
    if (t >= 0) { if (!(init = parse_decl(c, t))) return NULL; }
    else if (is_op(c, ';')) { if (next_tok(c)) return NULL; }
    else {
        Node *e = parse_assign(c);
        if (!e || expect(c, ';', "expected ';'")) return NULL;
        if (!(init = mk(c, N_EXPR, 0, e, NULL, NULL))) return NULL;
    }
    if (!is_op(c, ';') && !(cond = parse_assign(c))) return NULL;
    if (expect(c, ';', "expected ';'")) return NULL;
    if (!is_op(c, ')') && !(step = parse_assign(c))) return NULL;
    if (expect(c, ')', "expected ')'")) return NULL;
    c->loops++;
    body = parse_stmt(c);
    c->loops--;
    leave_scope(c);
    if (!body) return NULL;
    Node *n = mk(c, N_LOOP, 0, cond, body, step);
    if (n) n->d = init;
    return n;
}

static Node *parse_stmt_inner(Ctx *c) {
    if (is_op(c, ';')) return next_tok(c) ? NULL : mk(c, N_EMPTY, 0, NULL, NULL, NULL);
    if (is_op(c, '{')) {
        Node *head = NULL, **tail = &head;
        int h = 0;
        if (next_tok(c)) return NULL;
        c->scope++;
        while (!is_op(c, '}')) {
            if (c->tk == T_END) { fail_at(c, "expected '}'"); return NULL; }
            Node *s = parse_stmt(c);
            if (!s) return NULL;
            if (s->height > h) h = s->height;
            *tail = s;
            while (*tail) tail = &(*tail)->next;
        }
        leave_scope(c);
        if (next_tok(c)) return NULL;
        Node *n = mk(c, N_BLOCK, 0, NULL, NULL, NULL);
        if (n) { n->d = head; n->height = h + 1; }
        return n;
    }
    if (is_word(c, "if")) {
        if (next_tok(c)) return NULL;
        Node *cond = paren_expr(c), *a, *b = NULL;
        if (!cond || !(a = parse_stmt(c))) return NULL;
        if (is_word(c, "else")) {
            if (next_tok(c) || !(b = parse_stmt(c))) return NULL;
        }
        return mk(c, N_IF, 0, cond, a, b);
    }
    if (is_word(c, "while")) {
        if (next_tok(c)) return NULL;
        Node *cond = paren_expr(c), *body;
        if (!cond) return NULL;
        c->loops++;
        body = parse_stmt(c);
        c->loops--;
        return body ? mk(c, N_LOOP, 0, cond, body, NULL) : NULL;
    }
    if (is_word(c, "do")) {
        if (next_tok(c)) return NULL;
        c->loops++;
        Node *body = parse_stmt(c), *cond;
        c->loops--;
        if (!body) return NULL;
        if (!is_word(c, "while")) { fail_at(c, "expected 'while'"); return NULL; }
        if (next_tok(c) || !(cond = paren_expr(c)) || expect(c, ';', "expected ';'")) return NULL;
        return mk(c, N_DO, 0, cond, body, NULL);
    }
    if (is_word(c, "for")) return next_tok(c) ? NULL : parse_for(c);
    if (is_word(c, "break") || is_word(c, "continue")) {
        int kind = is_word(c, "break") ? N_BREAK : N_CONT;
        if (!c->loops) { fail_at(c, "break/continue outside a loop"); return NULL; }
        if (next_tok(c) || expect(c, ';', "expected ';'")) return NULL;
        return mk(c, kind, 0, NULL, NULL, NULL);
    }
    if (is_word(c, "return")) {
        if (next_tok(c)) return NULL;
        Node *e = parse_assign(c);
        if (!e || expect(c, ';', "expected ';'")) return NULL;
        return mk(c, N_RET, 0, e, NULL, NULL);
    }
    int t = parse_type(c);
    if (t == -2) return NULL;
    if (t >= 0) return parse_decl(c, t);
    Node *e = parse_assign(c);
    if (!e || expect(c, ';', "expected ';'")) return NULL;
    return mk(c, N_EXPR, 0, e, NULL, NULL);
}

static Node *parse_stmt(Ctx *c) {
    if (++c->depth > MAX_DEPTH / 2) { fail_at(c, "statements too deeply nested"); return NULL; }
    Node *n = parse_stmt_inner(c);
    c->depth--;
    return n;
}

/* ===== evaluator ===== */
static int err_overflow(void) {
    PyErr_SetString(PyExc_OverflowError, "result does not fit in the integer width");
    return -1;
}
static int err_zero(void) {
    PyErr_SetString(PyExc_ZeroDivisionError, "division by zero");
    return -1;
}
static int err_msg(const char *m) { PyErr_SetString(CError, m); return -1; }

static int as_double(const Val *v, double *d) {
    *d = v->is_f ? v->f : big_to_double(&v->i);
    if (!v->is_f && isinf(*d)) {
        PyErr_SetString(PyExc_OverflowError, "integer too large for double");
        return -1;
    }
    return 0;
}

static int truthy(const Val *v) { return v->is_f ? v->f != 0 : !big_is_zero(&v->i); }
static void set_bool(Val *v, int b) { v->is_f = 0; big_set_u(&v->i, b ? 1 : 0); }
static void set_f(Val *v, double d) { v->is_f = 1; v->f = d; }

static int convert(Val *v, int type) {
    if (type == TY_FLT && !v->is_f) {
        double d;
        if (as_double(v, &d)) return -1;
        set_f(v, d);
    } else if (type == TY_INT && v->is_f) {
        if (big_from_double(v->f, &v->i)) return err_overflow();
        v->is_f = 0;
    }
    return 0;
}

static int tick(Ctx *c) {
    if (++c->steps > c->max_steps) return err_msg("step limit exceeded (see max_steps)");
    if (!(c->steps & 0x3FF) && PyErr_CheckSignals()) return -1;
    return 0;
}

static int shift_count(const Val *v, int *s) {
    Big lim;
    big_set_u(&lim, (uint32_t)W * 32);
    if (big_neg_p(&v->i) || big_cmp(&v->i, &lim) >= 0) return big_neg_p(&v->i) ? err_msg("negative shift count") : err_overflow();
    *s = (int)v->i.w[0];
    return 0;
}

static int binary(int op, Val *a, const Val *b, Val *r) {
    int isf = a->is_f || b->is_f;
    int cmp = prec(op) == 6 || prec(op) == 7;
    double x = 0, y = 0;
    if (isf) {
        if (as_double(a, &x) || as_double(b, &y)) return -1;
    }
    if (cmp) {
        int lt, gt, eq;
        if (isf) { lt = x < y; gt = x > y; eq = x == y; }
        else { int k = big_cmp(&a->i, &b->i); lt = k < 0; gt = k > 0; eq = k == 0; }
        set_bool(r, op == '<' ? lt : op == '>' ? gt : op == OP2('<', '=') ? lt || eq :
                    op == OP2('>', '=') ? gt || eq : op == OP2('=', '=') ? eq : !eq);
        return 0;
    }
    if (isf) {
        switch (op) {
        case '+': set_f(r, x + y); return 0;
        case '-': set_f(r, x - y); return 0;
        case '*': set_f(r, x * y); return 0;
        case '/': if (y == 0) return err_zero(); set_f(r, x / y); return 0;
        case '%': if (y == 0) return err_zero(); set_f(r, fmod(x, y)); return 0;
        default: return err_msg("bit operators need integers");
        }
    }
    r->is_f = 0;
    int s;
    switch (op) {
    case '+': case '-':
        return big_add(&a->i, &b->i, &r->i, op == '-') ? err_overflow() : 0;
    case '*': return big_mul(&a->i, &b->i, &r->i) ? err_overflow() : 0;
    case '/': case '%':
        if (big_is_zero(&b->i)) return err_zero();
        return big_divmod(&a->i, &b->i, op == '/' ? &r->i : NULL,
                          op == '%' ? &r->i : NULL) ? err_overflow() : 0;
    case OP2('<', '<'):
        if (shift_count(b, &s)) return -1;
        return big_shl(&a->i, s, &r->i) ? err_overflow() : 0;
    case OP2('>', '>'):
        if (big_neg_p(&b->i)) return err_msg("negative shift count");
        if (shift_count(b, &s)) { PyErr_Clear(); s = W * 32; }
        big_shr(&a->i, s, &r->i);
        return 0;
    default:
        for (int i = 0; i < W; i++)
            r->i.w[i] = op == '&' ? a->i.w[i] & b->i.w[i] :
                        op == '|' ? a->i.w[i] | b->i.w[i] : a->i.w[i] ^ b->i.w[i];
        return 0;
    }
}

enum { F_ABS, F_SQRT, F_ISQRT, F_POW, F_POWMOD, F_GCD, F_MIN, F_MAX, F_SIN, F_COS, F_TAN,
       F_ASIN, F_ACOS, F_ATAN, F_ATAN2, F_EXP, F_LOG, F_LOG2, F_LOG10, F_FLOOR, F_CEIL,
       F_ROUND, F_FABS };

static int int_pow(const Big *base, const Big *exp, Big *r) {
    Big b = *base, acc;
    int bits = bitlen(exp->w, W);
    big_set_u(&acc, 1);
    for (int i = 0; i < bits; i++) {
        if ((exp->w[i / 32] >> (i % 32)) & 1u)
            if (big_mul(&acc, &b, &acc)) return err_overflow();
        if (i + 1 < bits && big_mul(&b, &b, &b)) return err_overflow();
        if (PyErr_CheckSignals()) return -1;
    }
    *r = acc;
    return 0;
}

static int int_powmod(const Big *base, const Big *exp, const Big *m, Big *r) {
    if (big_neg_p(exp) || big_neg_p(m) || big_is_zero(m))
        return err_msg("powmod needs exponent >= 0 and modulus > 0");
    Big b, acc, one;
    uint32_t t[2 * NL];
    big_divmod(base, m, NULL, &b);
    if (big_neg_p(&b)) big_add(&b, m, &b, 0);
    big_set_u(&one, 1);
    mag_divmod(one.w, W, m, NULL, &acc);
    for (int i = bitlen(exp->w, W) - 1; i >= 0; i--) {
        mag_mul(&acc, &acc, t);
        mag_divmod(t, 2 * W, m, NULL, &acc);
        if ((exp->w[i / 32] >> (i % 32)) & 1u) {
            mag_mul(&acc, &b, t);
            mag_divmod(t, 2 * W, m, NULL, &acc);
        }
        if (PyErr_CheckSignals()) return -1;
    }
    *r = acc;
    return 0;
}

static int call(int fn, Val *v, int n, Val *r) {
    int anyf = 0;
    for (int i = 0; i < n; i++) anyf |= v[i].is_f;
    if (fn == F_MIN || fn == F_MAX) {
        Val lt;
        if (binary('<', &v[0], &v[1], &lt)) return -1;
        *r = v[(truthy(&lt) ? 0 : 1) ^ (fn == F_MAX)];
        if (anyf) return convert(r, TY_FLT);
        return 0;
    }
    if (fn == F_ABS) {
        *r = v[0];
        if (r->is_f) r->f = fabs(r->f);
        else if (big_neg_p(&r->i)) {
            raw_negate(&r->i);
            if (big_neg_p(&r->i)) return err_overflow();
        }
        return 0;
    }
    if (fn == F_ISQRT || fn == F_POWMOD || fn == F_GCD) {
        if (anyf) return err_msg("function needs integer arguments");
        r->is_f = 0;
        if (fn == F_POWMOD) return int_powmod(&v[0].i, &v[1].i, &v[2].i, &r->i);
        if (fn == F_GCD) {
            Big a, b, m;
            big_mag(&v[0].i, &a);
            big_mag(&v[1].i, &b);
            while (!big_is_zero(&b)) {
                mag_divmod(a.w, W, &b, NULL, &m);
                a = b;
                b = m;
                if (PyErr_CheckSignals()) return -1;
            }
            r->i = a;
            return big_neg_p(&a) ? err_overflow() : 0;
        }
        if (big_neg_p(&v[0].i)) return err_msg("isqrt of a negative number");
        Big root, t;
        big_set_u(&root, 0);
        for (int bit = W * 16 - 1; bit >= 0; bit--) {
            t = root;
            t.w[bit / 32] |= 1u << (bit % 32);
            Big sq;
            if (!big_mul(&t, &t, &sq) && big_cmp(&sq, &v[0].i) <= 0) root = t;
        }
        r->i = root;
        return 0;
    }
    if (fn == F_POW && !anyf && !big_neg_p(&v[1].i)) {
        r->is_f = 0;
        return int_pow(&v[0].i, &v[1].i, &r->i);
    }
    if ((fn == F_FLOOR || fn == F_CEIL || fn == F_ROUND) && !anyf) { *r = v[0]; return 0; }
    double x, y = 0, z;
    if (as_double(&v[0], &x) || (n > 1 && as_double(&v[1], &y))) return -1;
    switch (fn) {
    case F_SQRT: z = sqrt(x); break;
    case F_POW: z = pow(x, y); break;
    case F_SIN: z = sin(x); break;
    case F_COS: z = cos(x); break;
    case F_TAN: z = tan(x); break;
    case F_ASIN: z = asin(x); break;
    case F_ACOS: z = acos(x); break;
    case F_ATAN: z = atan(x); break;
    case F_ATAN2: z = atan2(x, y); break;
    case F_EXP: z = exp(x); break;
    case F_LOG: z = log(x); break;
    case F_LOG2: z = log(x) / log(2.0); break;
    case F_LOG10: z = log10(x); break;
    case F_FLOOR: z = floor(x); break;
    case F_CEIL: z = ceil(x); break;
    case F_ROUND: z = round(x); break;
    default: z = fabs(x); break;
    }
    if (isnan(z) && !isnan(x) && !isnan(y)) {
        PyErr_SetString(PyExc_ValueError, "math domain error");
        return -1;
    }
    set_f(r, z);
    return 0;
}

static int eval(Ctx *c, const Node *n, Val *r) {
    Val a, b;
    if (tick(c)) return -1;
    switch (n->kind) {
    case N_LIT:
        *r = *n->lit;
        if (!r->is_f) { /* literals are stored at full width */
            uint32_t fill = big_neg_p(&r->i) ? 0xFFFFFFFFu : 0;
            for (int i = W; i < NL; i++)
                if (n->lit->i.w[i] != fill) return err_overflow();
        }
        return 0;
    case N_VAR: *r = c->vars[n->slot].v; return 0;
    case N_BIN:
        if (eval(c, n->a, &a) || eval(c, n->b, &b)) return -1;
        return binary(n->op, &a, &b, r);
    case N_AND: case N_OR: {
        if (eval(c, n->a, &a)) return -1;
        int t = truthy(&a);
        if (t == (n->kind == N_AND)) {
            if (eval(c, n->b, &b)) return -1;
            t = truthy(&b);
        }
        set_bool(r, t);
        return 0;
    }
    case N_COND:
        if (eval(c, n->a, &a)) return -1;
        return eval(c, truthy(&a) ? n->b : n->c, r);
    case N_UN:
        if (eval(c, n->a, &a)) return -1;
        if (n->op == '!') { set_bool(r, !truthy(&a)); return 0; }
        *r = a;
        if (n->op == '+') return 0;
        if (n->op == '~') {
            if (a.is_f) return err_msg("bit operators need integers");
            for (int i = 0; i < W; i++) r->i.w[i] = ~a.i.w[i];
            return 0;
        }
        if (a.is_f) { r->f = -a.f; return 0; }
        raw_negate(&r->i);
        if (!big_is_zero(&a.i) && big_neg_p(&a.i) == big_neg_p(&r->i)) return err_overflow();
        return 0;
    case N_CAST:
        if (eval(c, n->a, r)) return -1;
        return convert(r, n->op);
    case N_ASSIGN: {
        Var *v = &c->vars[n->a->slot];
        if (eval(c, n->b, &b)) return -1;
        if (n->op) {
            a = v->v;
            if (binary(n->op, &a, &b, r)) return -1;
        } else *r = b;
        if (convert(r, v->type)) return -1;
        v->v = *r;
        return 0;
    }
    case N_INCDEC: {
        Var *v = &c->vars[n->a->slot];
        a = v->v;
        set_bool(&b, 1);
        Val nv;
        if (binary(n->op, &a, &b, &nv) || convert(&nv, v->type)) return -1;
        v->v = nv;
        *r = n->type ? nv : a;
        return 0;
    }
    case N_CALL: {
        /* heap: three 4096-bit values are too big for a recursive frame */
        Val *args = PyMem_Malloc(3 * sizeof *args);
        if (!args) { PyErr_NoMemory(); return -1; }
        const Node *kid[3] = {n->a, n->b, n->c};
        int rc = 0;
        for (int i = 0; i < n->nargs && !rc; i++) rc = eval(c, kid[i], &args[i]);
        if (!rc) rc = call(n->op, args, n->nargs, r);
        PyMem_Free(args);
        return rc;
    }
    default: return err_msg("internal error");
    }
}

enum { S_ERR = -1, S_OK, S_BREAK, S_CONT, S_RET };

static int exec(Ctx *c, const Node *n) {
    Val v;
    int s;
    if (tick(c)) return S_ERR;
    switch (n->kind) {
    case N_EMPTY: return S_OK;
    case N_EXPR: return eval(c, n->a, &v) ? S_ERR : S_OK;
    case N_DECL:
        if (n->a) { if (eval(c, n->a, &v)) return S_ERR; }
        else set_bool(&v, 0);
        if (convert(&v, c->vars[n->slot].type)) return S_ERR;
        c->vars[n->slot].v = v;
        return S_OK;
    case N_BLOCK:
        for (const Node *k = n->d; k; k = k->next)
            if ((s = exec(c, k)) != S_OK) return s;
        return S_OK;
    case N_IF:
        if (eval(c, n->a, &v)) return S_ERR;
        if (truthy(&v)) return exec(c, n->b);
        return n->c ? exec(c, n->c) : S_OK;
    case N_LOOP: case N_DO: {
        for (const Node *k = n->d; k; k = k->next)
            if (exec(c, k) == S_ERR) return S_ERR;
        int first = n->kind == N_DO;
        for (;;) {
            if (tick(c)) return S_ERR;
            if (!first && n->a) {
                if (eval(c, n->a, &v)) return S_ERR;
                if (!truthy(&v)) return S_OK;
            }
            first = 0;
            s = exec(c, n->b);
            if (s == S_ERR || s == S_RET) return s;
            if (s == S_BREAK) return S_OK;
            if (n->c && eval(c, n->c, &v)) return S_ERR;
        }
    }
    case N_BREAK: return S_BREAK;
    case N_CONT: return S_CONT;
    case N_RET: return eval(c, n->a, &c->ret) ? S_ERR : S_RET;
    default: return S_ERR;
    }
}

/* ===== direct native operations ===== */
#define BINOP(name, expr, pyop, zcheck) \
static PyObject *op_##name(PyObject *s, PyObject *const *a, Py_ssize_t n) { \
    (void)s; \
    if (n != 2) { PyErr_SetString(PyExc_TypeError, #name " takes 2 arguments"); return NULL; } \
    if (PyFloat_CheckExact(a[0]) && PyFloat_CheckExact(a[1])) { \
        double x = PyFloat_AS_DOUBLE(a[0]), y = PyFloat_AS_DOUBLE(a[1]); \
        if (zcheck && y == 0) { err_zero(); return NULL; } \
        return PyFloat_FromDouble(expr); \
    } \
    return pyop; \
}
BINOP(add, x + y, PyNumber_Add(a[0], a[1]), 0)
BINOP(sub, x - y, PyNumber_Subtract(a[0], a[1]), 0)
BINOP(mul, x * y, PyNumber_Multiply(a[0], a[1]), 0)
BINOP(div, x / y, PyNumber_TrueDivide(a[0], a[1]), 1)
BINOP(power, pow(x, y), PyNumber_Power(a[0], a[1], Py_None), 0)

#define UNOP(name, fn) \
static PyObject *op_##name(PyObject *s, PyObject *o) { \
    (void)s; \
    double x = PyFloat_AsDouble(o); \
    if (x == -1.0 && PyErr_Occurred()) return NULL; \
    double z = fn(x); \
    if (isnan(z) && !isnan(x)) { \
        PyErr_SetString(PyExc_ValueError, "math domain error"); return NULL; } \
    return PyFloat_FromDouble(z); \
}
UNOP(sqrt, sqrt)
UNOP(sin, sin)
UNOP(cos, cos)
UNOP(tan, tan)
UNOP(exp, exp)
UNOP(log, log)

static int get_doubles(PyObject *o, Py_buffer *b) {
    if (PyObject_GetBuffer(o, b, PyBUF_FORMAT | PyBUF_C_CONTIGUOUS)) return -1;
    if (b->itemsize != sizeof(double) || !b->format || strcmp(b->format, "d")) {
        PyBuffer_Release(b);
        PyErr_SetString(PyExc_TypeError, "expected a buffer of doubles, e.g. array('d', ...)");
        return -1;
    }
    return 0;
}

/* new zero-filled array('d') of n items */
static PyObject *new_array(Py_ssize_t n) {
    PyObject *mod = PyImport_ImportModule("array");
    if (!mod) return NULL;
    PyObject *one = PyObject_CallMethod(mod, "array", "s[d]", "d", 0.0);
    Py_DECREF(mod);
    if (!one) return NULL;
    PyObject *out = PySequence_Repeat(one, n);
    Py_DECREF(one);
    return out;
}

enum { V_ADD, V_SUB, V_MUL, V_DIV, V_HYPOT, V_DOT, V_POLY };

static PyObject *vec(PyObject *args, int op) {
    PyObject *o1, *o2, *out = NULL;
    Py_buffer a, b, r;
    if (!PyArg_ParseTuple(args, "OO", &o1, &o2)) return NULL;
    if (get_doubles(o1, &a)) return NULL;
    if (get_doubles(o2, &b)) { PyBuffer_Release(&a); return NULL; }
    Py_ssize_t na = a.len / 8, nb = b.len / 8;
    const double *x = a.buf, *y = b.buf;
    if (op != V_POLY && na != nb) {
        PyErr_SetString(PyExc_ValueError, "arrays must have the same length");
    } else if (op == V_DOT) {
        double sum = 0;
        for (Py_ssize_t i = 0; i < na; i++) sum += x[i] * y[i];
        out = PyFloat_FromDouble(sum);
    } else {
        Py_ssize_t n = op == V_POLY ? nb : na;
        out = new_array(n);
        if (out && PyObject_GetBuffer(out, &r, PyBUF_WRITABLE)) Py_CLEAR(out);
        if (out) {
            double *z = r.buf;
            for (Py_ssize_t i = 0; i < n; i++) {
                switch (op) {
                case V_ADD: z[i] = x[i] + y[i]; break;
                case V_SUB: z[i] = x[i] - y[i]; break;
                case V_MUL: z[i] = x[i] * y[i]; break;
                case V_DIV: z[i] = x[i] / y[i]; break; /* IEEE: x/0 -> inf or nan */
                case V_HYPOT: z[i] = sqrt(x[i] * x[i] + y[i] * y[i]); break;
                default: { /* coefficients, highest degree first */
                    double v = 0;
                    for (Py_ssize_t k = 0; k < na; k++) v = v * y[i] + x[k];
                    z[i] = v;
                }
                }
            }
            PyBuffer_Release(&r);
        }
    }
    PyBuffer_Release(&a);
    PyBuffer_Release(&b);
    return out;
}

#define VECOP(name, code) \
static PyObject *op_##name(PyObject *s, PyObject *args) { (void)s; return vec(args, code); }
VECOP(vadd, V_ADD)
VECOP(vsub, V_SUB)
VECOP(vmul, V_MUL)
VECOP(vdiv, V_DIV)
VECOP(vhypot, V_HYPOT)
VECOP(dot, V_DOT)
VECOP(polyval, V_POLY)

#define FAST(n) {#n, (PyCFunction)(void (*)(void))op_##n, METH_FASTCALL, NULL}
#define ONE(n) {#n, op_##n, METH_O, NULL}
#define VEC(n) {#n, op_##n, METH_VARARGS, NULL}
static PyMethodDef op_methods[] = {
    FAST(add), FAST(sub), FAST(mul), FAST(div), FAST(power),
    ONE(sqrt), ONE(sin), ONE(cos), ONE(tan), ONE(exp), ONE(log),
    VEC(vadd), VEC(vsub), VEC(vmul), VEC(vdiv), VEC(vhypot), VEC(dot), VEC(polyval),
    {NULL, NULL, 0, NULL}
};

/* ===== Python bindings ===== */
/* bits == 0: start at 64 bits and double on overflow */
static int width_range(unsigned bits, int *lo, int *hi) {
    if (!bits) { *lo = 2; *hi = NL; return 0; }
    for (int w = 2; w <= NL; w *= 2)
        if (bits == (unsigned)w * 32) { *lo = *hi = w; return 0; }
    PyErr_SetString(PyExc_ValueError, "bits must be 0, 64, 128, 256, 512, 1024, 2048, 4096 or 8192");
    return -1;
}


static int from_py(PyObject *o, Val *v) {
    if (PyFloat_Check(o)) {
        set_f(v, PyFloat_AsDouble(o));
        return 0;
    }
    if (!PyLong_Check(o)) {
        PyErr_SetString(PyExc_TypeError, "variables must be int, float or bool");
        return -1;
    }
    int over = 0;
    long long small = PyLong_AsLongLongAndOverflow(o, &over);
    if (!over) { /* fast path: fits in 64 bits */
        if (small == -1 && PyErr_Occurred()) return -1;
        v->is_f = 0;
        memset(&v->i, small < 0 ? 0xFF : 0, sizeof v->i);
        v->i.w[0] = (uint32_t)(uint64_t)small;
        v->i.w[1] = (uint32_t)((uint64_t)small >> 32);
        return 0;
    }
    PyObject *hex = PyNumber_ToBase(o, 16);
    if (!hex) return -1;
    const char *s = PyUnicode_AsUTF8AndSize(hex, NULL);
    if (!s) { Py_DECREF(hex); return -1; }
    int neg = *s == '-';
    s += neg + 2;
    size_t len = strlen(s);
    uint32_t m[NL] = {0};
    int bad = len > W * 8;
    for (size_t i = 0; !bad && i < len; i++)
        m[i / 8] |= (uint32_t)hexval(s[len - 1 - i]) << (4 * (i % 8));
    Py_DECREF(hex);
    v->is_f = 0;
    if (bad || big_from_mag(&v->i, m, W, neg)) return err_overflow();
    return 0;
}

static PyObject *to_py(const Val *v) {
    if (v->is_f) return PyFloat_FromDouble(v->f);
    uint32_t fill = big_neg_p(&v->i) ? 0xFFFFFFFFu : 0;
    int k = 2;
    while (k < W && v->i.w[k] == fill) k++;
    if (k == W && (v->i.w[1] >> 31) == (fill & 1u))
        return PyLong_FromLongLong((long long)(((uint64_t)v->i.w[1] << 32) | v->i.w[0]));
    static const char digits[] = "0123456789abcdef";
    char s[NL * 8 + 2], *p = s;
    Big m;
    big_mag(&v->i, &m);
    if (big_neg_p(&v->i)) *p++ = '-';
    for (int i = W * 8 - 1; i >= 0; i--)
        *p++ = digits[(m.w[i / 8] >> (4 * (i % 8))) & 15];
    *p = 0;
    return PyLong_FromString(s, NULL, 16);
}

static int load_vars(Ctx *c, PyObject *vars) {
    if (!vars || vars == Py_None) return 0;
    if (!PyDict_Check(vars)) {
        PyErr_SetString(PyExc_TypeError, "variables must be a dict");
        return -1;
    }
    PyObject *k, *o;
    Py_ssize_t pos = 0, len;
    while (PyDict_Next(vars, &pos, &k, &o)) {
        const char *s = PyUnicode_Check(k) ? PyUnicode_AsUTF8AndSize(k, &len) : NULL;
        int ok = s && len > 0 && len < 64 && is_alpha(s[0]);
        for (Py_ssize_t i = 1; ok && i < len; i++) ok = is_alpha(s[i]) || is_digit(s[i]);
        if (!ok) {
            if (!PyErr_Occurred()) PyErr_SetString(PyExc_ValueError, "invalid variable name");
            return -1;
        }
        int slot = add_var(c, s, (int)len, TY_AUTO);
        if (slot < 0 || from_py(o, &c->vars[slot].v)) return -1;
        c->vars[slot].type = c->vars[slot].v.is_f ? TY_FLT : TY_INT;
    }
    return 0;
}

static PyObject *collect_vars(Ctx *c) {
    PyObject *d = PyDict_New();
    for (int i = 0; d && i < c->nvars; i++) {
        if (!c->vars[i].top) continue;
        PyObject *o = to_py(&c->vars[i].v);
        if (!o || PyDict_SetItemString(d, c->vars[i].name, o)) Py_CLEAR(d);
        Py_XDECREF(o);
    }
    return d;
}

static PyObject *run_once(const char *src, PyObject *vars, unsigned long long max_steps,
                          int is_exec) {
    PyObject *out = NULL;
    int width = W;
    Ctx *c = PyMem_Calloc(1, sizeof *c);
    if (!c) return PyErr_NoMemory();
    c->vars = PyMem_Malloc(MAX_VARS * sizeof *c->vars);
    if (!c->vars) { PyErr_NoMemory(); goto done; }
    c->src = c->p = c->start = src;
    c->max_steps = max_steps;
    if (load_vars(c, vars)) goto done;
    W = NL; /* parse literals at full width */
    if (next_tok(c)) goto done;
    if (!is_exec) {
        Val v;
        Node *e = parse_assign(c);
        if (!e) goto done;
        if (c->tk != T_END) { fail_at(c, "unexpected text after expression"); goto done; }
        W = width;
        if (!eval(c, e, &v)) out = to_py(&v);
    } else {
        Node *head = NULL, **tail = &head;
        while (c->tk != T_END) {
            if (!(*tail = parse_stmt(c))) goto done;
            while (*tail) tail = &(*tail)->next;
        }
        W = width;
        int s = S_OK;
        for (Node *k = head; k && s == S_OK; k = k->next) s = exec(c, k);
        if (s == S_RET) out = to_py(&c->ret);
        else if (s == S_OK) out = collect_vars(c);
    }
done:
    while (c->nodes) {
        Node *n = c->nodes;
        c->nodes = n->all;
        PyMem_Free(n->lit);
        PyMem_Free(n);
    }
    PyMem_Free(c->vars);
    PyMem_Free(c);
    return out;
}


static PyObject *run(PyObject *args, PyObject *kw, int is_exec) {
    static char *names[] = {"source", "variables", "max_steps", "bits", NULL};
    const char *src;
    PyObject *vars = NULL, *out = NULL;
    unsigned long long max_steps = 10000000ULL;
    unsigned bits = 0;
    int lo, hi, saved = W;
    if (!PyArg_ParseTupleAndKeywords(args, kw, "s|O$KI", names, &src, &vars, &max_steps, &bits))
        return NULL;
    if (width_range(bits, &lo, &hi)) return NULL;
    for (int w = lo; w <= hi; w *= 2) {
        W = w;
        out = run_once(src, vars, max_steps, is_exec);
        if (out || w == hi || !PyErr_ExceptionMatches(PyExc_OverflowError)) break;
        PyErr_Clear();
    }
    W = saved;
    return out;
}

static PyObject *py_evalc(PyObject *self, PyObject *args, PyObject *kw) {
    (void)self;
    return run(args, kw, 0);
}
static PyObject *py_execc(PyObject *self, PyObject *args, PyObject *kw) {
    (void)self;
    return run(args, kw, 1);
}


/* ===== custom(): parse once, call many times ===== */
typedef struct { Ctx c; Node *root; int nparams, is_exec, busy, lo, hi; void *froot, *iroot, *cls; } Custom;

static void cl_free(void *list);

static void custom_free(Custom *f) {
    if (!f) return;
    cl_free(f->cls);
    while (f->c.nodes) {
        Node *n = f->c.nodes;
        f->c.nodes = n->all;
        PyMem_Free(n->lit);
        PyMem_Free(n);
    }
    PyMem_Free(f->c.vars);
    PyMem_Free(f);
}

static void custom_destroy(PyObject *cap) { custom_free(PyCapsule_GetPointer(cap, NULL)); }

/* ----- fast path for pure expressions: int64 / double, 1 = fall back ----- */
typedef struct { int is_f; long long i; double f; } Num;
#define NUMD(n) ((n).is_f ? (n).f : (double)(n).i)
#define NUMT(n) ((n).is_f ? (n).f != 0 : (n).i != 0)

static int fast(const Num *vars, const Node *n, Num *r) {
    Num a, b;
    switch (n->kind) {
    case N_LIT: {
        const Val *v = n->lit;
        r->is_f = v->is_f;
        if (v->is_f) { r->f = v->f; return 0; }
        if (used(v->i.w, NL) > 2 || (v->i.w[1] >> 31)) return 1;
        r->i = (long long)(((uint64_t)v->i.w[1] << 32) | v->i.w[0]);
        return 0;
    }
    case N_VAR: *r = vars[n->slot]; return 0;
    case N_COND:
        if (fast(vars, n->a, &a)) return 1;
        return fast(vars, NUMT(a) ? n->b : n->c, r);
    case N_AND: case N_OR: {
        if (fast(vars, n->a, &a)) return 1;
        int t = NUMT(a);
        if (t == (n->kind == N_AND)) {
            if (fast(vars, n->b, &b)) return 1;
            t = NUMT(b);
        }
        r->is_f = 0; r->i = t;
        return 0;
    }
    case N_UN:
        if (fast(vars, n->a, r)) return 1;
        if (n->op == '+') return 0;
        if (n->op == '!') { r->i = !NUMT(*r); r->is_f = 0; return 0; }
        if (n->op != '-') return 1;
        if (r->is_f) r->f = -r->f;
        else if (r->i == INT64_MIN) return 1;
        else r->i = -r->i;
        return 0;
    case N_BIN: break;
    default: return 1;
    }
    if (fast(vars, n->a, &a) || fast(vars, n->b, &b)) return 1;
    int isf = a.is_f | b.is_f;
    double x = 0, y = 0;
    if (isf) { x = NUMD(a); y = NUMD(b); }
#define CMP(o) do { r->i = isf ? x o y : a.i o b.i; r->is_f = 0; return 0; } while (0)
    switch (n->op) {
    case '<': CMP(<);
    case '>': CMP(>);
    case OP2('<', '='): CMP(<=);
    case OP2('>', '='): CMP(>=);
    case OP2('=', '='): CMP(==);
    case OP2('!', '='): CMP(!=);
    }
    r->is_f = isf;
    if (isf) {
        switch (n->op) {
        case '+': r->f = x + y; return 0;
        case '-': r->f = x - y; return 0;
        case '*': r->f = x * y; return 0;
        case '/': if (y == 0) return 1; r->f = x / y; return 0;
        default: return 1;
        }
    }
    long long p = a.i, q = b.i;
    switch (n->op) {
    case '+':
        if ((q > 0 && p > INT64_MAX - q) || (q < 0 && p < INT64_MIN - q)) return 1;
        r->i = p + q; return 0;
    case '-':
        if ((q < 0 && p > INT64_MAX + q) || (q > 0 && p < INT64_MIN + q)) return 1;
        r->i = p - q; return 0;
    case '*':
        /* cheap check: both within 31 bits; otherwise use the big path */
        if (p < -2147483647LL || p > 2147483647LL || q < -2147483647LL || q > 2147483647LL)
            return 1;
        r->i = p * q; return 0;
    case '/': case '%':
        if (q == 0 || (q == -1 && p == INT64_MIN)) return 1;
        r->i = n->op == '/' ? p / q : p % q; return 0;
    case '&': r->i = p & q; return 0;
    case '|': r->i = p | q; return 0;
    case '^': r->i = p ^ q; return 0;
    default: return 1;
    }
}

/* returns 1 to fall back; otherwise *out holds the result (NULL on error) */
static int fast_call(const Node *root, int np, PyObject *const *args, PyObject **out) {
    Num vars[16], r;
    if (np > 16) return 1;
    for (int i = 0; i < np; i++) {
        if (PyFloat_CheckExact(args[i])) {
            vars[i].is_f = 1;
            vars[i].f = PyFloat_AS_DOUBLE(args[i]);
        } else if (PyLong_CheckExact(args[i])) {
            int over = 0;
            vars[i].is_f = 0;
            vars[i].i = PyLong_AsLongLongAndOverflow(args[i], &over);
            if (over) return 1;
        } else return 1;
    }
    if (fast(vars, root, &r)) return 1;
    *out = r.is_f ? PyFloat_FromDouble(r.f) : PyLong_FromLongLong(r.i);
    return 0;
}

/* ----- closure compiler: each operation is bound to a ready C function ----- */
typedef union { double d; long long i; } U;
typedef struct Cl Cl;
typedef U (*ClFn)(const Cl *, const U *, int *);
struct Cl { ClFn fn; Cl *l, *r, *all; U k; int slot; };

#define RUN(c) ((c)->fn((c), v, bad))
#define FN(name) static U name(const Cl *s, const U *v, int *bad)
FN(c_const) { (void)v; (void)bad; return s->k; }
FN(c_var) { (void)bad; return v[s->slot]; }

/* five shapes per operator, so leaves cost no extra call */
#define SHAPES(name, T, body) \
static inline U name##_do(T x, T y, int *bad) { U o; (void)bad; body; return o; } \
FN(name##_gg) { T x = RUN(s->l).T##_m; return name##_do(x, RUN(s->r).T##_m, bad); } \
FN(name##_gc) { return name##_do(RUN(s->l).T##_m, s->k.T##_m, bad); } \
FN(name##_gv) { return name##_do(RUN(s->l).T##_m, v[s->slot].T##_m, bad); } \
FN(name##_vc) { return name##_do(v[s->slot].T##_m, s->k.T##_m, bad); } \
FN(name##_vv) { return name##_do(v[s->l->slot].T##_m, v[s->slot].T##_m, bad); }
typedef double dbl;
typedef long long i64;
#define dbl_m d
#define i64_m i

SHAPES(fadd, dbl, o.d = x + y)
SHAPES(fsub, dbl, o.d = x - y)
SHAPES(fmul, dbl, o.d = x * y)
SHAPES(fdiv, dbl, if (y == 0) { *bad = 1; o.d = 0; } else o.d = x / y)
SHAPES(iadd, i64, if ((y > 0 && x > INT64_MAX - y) || (y < 0 && x < INT64_MIN - y))
                  { *bad = 1; o.i = 0; } else o.i = x + y)
SHAPES(isub, i64, if ((y < 0 && x > INT64_MAX + y) || (y > 0 && x < INT64_MIN + y))
                  { *bad = 1; o.i = 0; } else o.i = x - y)
SHAPES(imul, i64, if (x < -2147483647LL || x > 2147483647LL || y < -2147483647LL ||
                      y > 2147483647LL) { *bad = 1; o.i = 0; } else o.i = x * y)
SHAPES(idiv, i64, if (y == 0 || (y == -1 && x == INT64_MIN)) { *bad = 1; o.i = 0; }
                  else o.i = x / y)
SHAPES(imod, i64, if (y == 0 || (y == -1 && x == INT64_MIN)) { *bad = 1; o.i = 0; }
                  else o.i = x % y)

#define MATH(name, expr) FN(name) { double x = RUN(s->l).d; U o; o.d = (expr); \
    if (isnan(o.d) && !isnan(x)) *bad = 1; return o; }
MATH(m_sqrt, sqrt(x))
MATH(m_sin, sin(x))
MATH(m_cos, cos(x))
MATH(m_tan, tan(x))
MATH(m_exp, exp(x))
MATH(m_log, log(x))
MATH(m_abs, fabs(x))
FN(m_neg) { U o; o.d = -RUN(s->l).d; return o; }
FN(m_ineg) { U o = RUN(s->l); if (o.i == INT64_MIN) *bad = 1; else o.i = -o.i; return o; }

static Cl *cl_new(Cl **list, ClFn fn, Cl *l, Cl *r) {
    Cl *c = PyMem_Calloc(1, sizeof *c);
    if (!c) return NULL;
    c->fn = fn; c->l = l; c->r = r;
    c->all = *list; *list = c;
    return c;
}

static void cl_free(void *list) {
    for (Cl *c = list, *next; c; c = next) {
        next = c->all;
        PyMem_Free(c);
    }
}

static int has_var(const Node *n) {
    if (!n) return 0;
    if (n->kind == N_VAR) return 1;
    return has_var(n->a) || has_var(n->b) || has_var(n->c);
}

/* NULL means "not compilable": the caller keeps using the general engine */
static Cl *chain(Cl **list, const Node *n, int flt) {
    Cl *c, *l, *r;
    if (!has_var(n)) { /* constant folding */
        Num k;
        if (n->kind == N_CALL || fast(NULL, n, &k) || (!flt && k.is_f)) return NULL;
        if (!(c = cl_new(list, c_const, NULL, NULL))) return NULL;
        if (flt) c->k.d = NUMD(k); else c->k.i = k.i;
        return c;
    }
    if (n->kind == N_VAR) {
        if ((c = cl_new(list, c_var, NULL, NULL))) c->slot = n->slot;
        return c;
    }
    if (n->kind == N_UN) {
        if (!(l = chain(list, n->a, flt))) return NULL;
        if (n->op == '+') return l;
        return n->op == '-' ? cl_new(list, flt ? m_neg : m_ineg, l, NULL) : NULL;
    }
    if (n->kind == N_CALL && flt && n->nargs == 1) {
        ClFn fn = n->op == F_SQRT ? m_sqrt : n->op == F_SIN ? m_sin : n->op == F_COS ? m_cos :
                  n->op == F_TAN ? m_tan : n->op == F_EXP ? m_exp : n->op == F_LOG ? m_log :
                  n->op == F_ABS || n->op == F_FABS ? m_abs : NULL;
        /* the argument must itself be a float */
        if (!fn || !has_var(n->a) || !(l = chain(list, n->a, flt))) return NULL;
        return cl_new(list, fn, l, NULL);
    }
    if (n->kind != N_BIN) return NULL;
#define PICK(p) { p##_gg, p##_gc, p##_gv, p##_vc, p##_vv }
    static const ClFn ff[4][5] = {PICK(fadd), PICK(fsub), PICK(fmul), PICK(fdiv)};
    static const ClFn ii[5][5] = {PICK(iadd), PICK(isub), PICK(imul), PICK(idiv), PICK(imod)};
    const char *ops = "+-*/%";
    const char *at = n->op < 256 ? strchr(ops, n->op) : NULL;
    if (!at || !*at || (flt && n->op == '%')) return NULL;
    if (!(l = chain(list, n->a, flt)) || !(r = chain(list, n->b, flt))) return NULL;
    int shape = 0;
    if (r->fn == c_const) shape = l->fn == c_var ? 3 : 1;
    else if (r->fn == c_var) shape = l->fn == c_var ? 4 : 2;
    int op = (int)(at - ops);
    if (!(c = cl_new(list, flt ? ff[op][shape] : ii[op][shape], l, r))) return NULL;
    if (shape == 1) c->k = r->k;
    if (shape == 2 || shape == 4) c->slot = r->slot;
    if (shape == 3) { c->k = r->k; c->slot = l->slot; }
    return c;
}

/* 1 = handled; 0 = use the general engine (mixed types, overflow, errors) */
static int chain_call(const Cl *froot, const Cl *iroot, int np, PyObject *const *args,
                      PyObject **out) {
    U v[16];
    int bad = 0;
    if (np < 1 || np > 16) return 0;
    if (froot && PyFloat_CheckExact(args[0])) {
        for (int i = 0; i < np; i++) {
            if (!PyFloat_CheckExact(args[i])) return 0;
            v[i].d = PyFloat_AS_DOUBLE(args[i]);
        }
        U z = froot->fn(froot, v, &bad);
        if (bad) return 0;
        *out = PyFloat_FromDouble(z.d);
        return 1;
    }
    if (iroot && PyLong_CheckExact(args[0])) {
        for (int i = 0; i < np; i++) {
            int over = 0;
            if (!PyLong_CheckExact(args[i])) return 0;
            v[i].i = PyLong_AsLongLongAndOverflow(args[i], &over);
            if (over) return 0;
        }
        U z = iroot->fn(iroot, v, &bad);
        if (bad) return 0;
        *out = PyLong_FromLongLong(z.i);
        return 1;
    }
    return 0;
}

/* ----- array mode: evaluate the tree block by block, in double ----- */
#define CH 128
static int vev(const double **src, const int *is_arr, const double *scalar,
               const Node *n, Py_ssize_t off, int len, double *out) {
    double t[CH];
    int i;
#define LOOP(e) do { for (i = 0; i < len; i++) out[i] = (e); return 0; } while (0)
#define SUB(node, dst) if (vev(src, is_arr, scalar, node, off, len, dst)) return 1
    switch (n->kind) {
    case N_LIT: {
        double v = n->lit->is_f ? n->lit->f : big_to_double(&n->lit->i);
        LOOP(v);
    }
    case N_VAR:
        if (is_arr[n->slot]) LOOP(src[n->slot][off + i]);
        LOOP(scalar[n->slot]);
    case N_UN:
        SUB(n->a, out);
        if (n->op == '+') return 0;
        if (n->op == '-') LOOP(-out[i]);
        return 1;
    case N_BIN:
        SUB(n->a, out);
        SUB(n->b, t);
        if (n->op == '+') LOOP(out[i] + t[i]);
        if (n->op == '-') LOOP(out[i] - t[i]);
        if (n->op == '*') LOOP(out[i] * t[i]);
        if (n->op == '/') LOOP(out[i] / t[i]);
        return 1;
    case N_CALL:
        if (n->nargs != 1) return 1;
        SUB(n->a, out);
        switch (n->op) {
        case F_SQRT: LOOP(sqrt(out[i]));
        case F_SIN: LOOP(sin(out[i]));
        case F_COS: LOOP(cos(out[i]));
        case F_EXP: LOOP(exp(out[i]));
        case F_LOG: LOOP(log(out[i]));
        case F_ABS: case F_FABS: LOOP(fabs(out[i]));
        default: return 1;
        }
    default: return 1;
    }
}

static PyObject *array_call(const Node *root, int np, PyObject *const *args) {
    Py_buffer buf[16], r;
    const double *src[16];
    double scalar[16], block[CH];
    int is_arr[16] = {0};
    Py_ssize_t len = -1;
    PyObject *out = NULL;
    for (int i = 0; i < np; i++) {
        if (PyObject_CheckBuffer(args[i])) {
            if (get_doubles(args[i], &buf[i])) goto done;
            is_arr[i] = 1;
            src[i] = buf[i].buf;
            if (len >= 0 && buf[i].len / 8 != len) {
                PyErr_SetString(PyExc_ValueError, "arrays must have the same length");
                goto done;
            }
            len = buf[i].len / 8;
        } else {
            scalar[i] = PyFloat_AsDouble(args[i]);
            if (scalar[i] == -1.0 && PyErr_Occurred()) goto done;
        }
    }
    out = new_array(len);
    if (out && PyObject_GetBuffer(out, &r, PyBUF_WRITABLE)) Py_CLEAR(out);
    if (!out) goto done;
    for (Py_ssize_t off = 0; off < len; off += CH) {
        int m = len - off < CH ? (int)(len - off) : CH;
        if (vev(src, is_arr, scalar, root, off, m, block) || PyErr_CheckSignals()) {
            if (!PyErr_Occurred())
                PyErr_SetString(CError, "this expression is not supported with arrays");
            PyBuffer_Release(&r);
            Py_CLEAR(out);
            goto done;
        }
        memcpy((double *)r.buf + off, block, (size_t)m * 8);
    }
    PyBuffer_Release(&r);
done:
    for (int i = 0; i < np; i++)
        if (is_arr[i]) PyBuffer_Release(&buf[i]);
    return out;
}

static PyObject *custom_once(Custom *f, PyObject *const *args);

static PyObject *custom_call(PyObject *cap, PyObject *const *args, Py_ssize_t n) {
    Custom *f = PyCapsule_GetPointer(cap, NULL);
    if (!f) return NULL;
    Ctx *c = &f->c;
    if (n != f->nparams) {
        PyErr_Format(PyExc_TypeError, "expected %d arguments, got %zd", f->nparams, n);
        return NULL;
    }
    if (!f->is_exec && f->nparams <= 16)
        for (Py_ssize_t i = 0; i < n; i++)
            if (PyObject_CheckBuffer(args[i])) return array_call(f->root, f->nparams, args);
    PyObject *quick;
    if (chain_call(f->froot, f->iroot, f->nparams, args, &quick)) return quick;
    if (!f->is_exec && c->max_steps >= 1000 && !fast_call(f->root, f->nparams, args, &quick))
        return quick;
    if (f->busy) {
        PyErr_SetString(CError, "this function is already running");
        return NULL;
    }
    f->busy = 1;
    PyObject *out = NULL;
    int saved = W;
    for (int w = f->lo; w <= f->hi; w *= 2) {
        W = w;
        out = custom_once(f, args);
        if (out || w == f->hi || !PyErr_ExceptionMatches(PyExc_OverflowError)) break;
        PyErr_Clear();
    }
    W = saved;
    f->busy = 0;
    return out;
}

static PyObject *custom_once(Custom *f, PyObject *const *args) {
    Ctx *c = &f->c;
    PyObject *out = NULL;
    for (int i = 0; i < c->nvars; i++) {
        if (i < f->nparams) {
            if (from_py(args[i], &c->vars[i].v)) goto done;
            c->vars[i].type = c->vars[i].v.is_f ? TY_FLT : TY_INT;
        } else memset(&c->vars[i].v, 0, sizeof(Val));
    }
    c->steps = 0;
    if (!f->is_exec) {
        Val v;
        if (!eval(c, f->root, &v)) out = to_py(&v);
    } else {
        int s = S_OK;
        for (Node *k = f->root; k && s == S_OK; k = k->next) s = exec(c, k);
        if (s == S_RET) out = to_py(&c->ret);
        else if (s == S_OK) out = collect_vars(c);
    }
done:
    return out;
}

static PyMethodDef custom_def = {
    "custom_function", (PyCFunction)(void (*)(void))custom_call, METH_FASTCALL,
    "Function created by ex_c_use_me.custom()."
};

static PyObject *py_custom(PyObject *self, PyObject *args, PyObject *kw) {
    (void)self;
    static char *names[] = {"source", "params", "max_steps", "bits", NULL};
    const char *src;
    PyObject *params = NULL, *seq = NULL;
    unsigned bits = 0;
    unsigned long long max_steps = 10000000ULL;
    if (!PyArg_ParseTupleAndKeywords(args, kw, "s|O$KI", names, &src, &params, &max_steps, &bits))
        return NULL;
    int lo, hi;
    if (width_range(bits, &lo, &hi)) return NULL;
    Custom *f = PyMem_Calloc(1, sizeof *f);
    if (!f) return PyErr_NoMemory();
    f->lo = lo;
    f->hi = hi;
    Ctx *c = &f->c;
    c->vars = PyMem_Malloc(MAX_VARS * sizeof *c->vars);
    if (!c->vars) { PyErr_NoMemory(); goto fail; }
    c->src = c->p = c->start = src;
    c->max_steps = max_steps;
    if (params) {
        if (PyUnicode_Check(params)) {
            PyErr_SetString(PyExc_TypeError, "params must be a list or tuple of names");
            goto fail;
        }
        seq = PySequence_Fast(params, "params must be a list or tuple of names");
        if (!seq) goto fail;
        for (Py_ssize_t i = 0; i < PySequence_Fast_GET_SIZE(seq); i++) {
            Py_ssize_t len = 0;
            PyObject *o = PySequence_Fast_GET_ITEM(seq, i);
            const char *s = PyUnicode_Check(o) ? PyUnicode_AsUTF8AndSize(o, &len) : NULL;
            int ok = s && len > 0 && len < 64 && is_alpha(s[0]);
            for (Py_ssize_t k = 1; ok && k < len; k++) ok = is_alpha(s[k]) || is_digit(s[k]);
            if (!ok) {
                if (!PyErr_Occurred()) PyErr_SetString(PyExc_ValueError, "invalid parameter name");
                goto fail;
            }
            if (add_var(c, s, (int)len, TY_AUTO) < 0) goto fail;
            f->nparams++;
        }
        Py_CLEAR(seq);
    }
    f->is_exec = strchr(src, ';') || strchr(src, '{');
    if (next_tok(c)) goto fail;
    if (!f->is_exec) {
        if (!(f->root = parse_assign(c))) goto fail;
        if (c->tk != T_END) { fail_at(c, "unexpected text after expression"); goto fail; }
    } else {
        Node **tail = &f->root;
        while (c->tk != T_END) {
            if (!(*tail = parse_stmt(c))) goto fail;
            while (*tail) tail = &(*tail)->next;
        }
    }
    c->src = c->p = c->start = NULL;
    if (!f->is_exec) {
        Cl *list = NULL;
        /* a constant formula stays on the general engine to keep its type */
        if (has_var(f->root)) {
            f->froot = chain(&list, f->root, 1);
            f->iroot = chain(&list, f->root, 0);
        }
        f->cls = list;
    }
    PyObject *cap = PyCapsule_New(f, NULL, custom_destroy);
    if (!cap) goto fail;
    PyObject *fn = PyCFunction_New(&custom_def, cap);
    Py_DECREF(cap);
    return fn;
fail:
    Py_XDECREF(seq);
    custom_free(f);
    return NULL;
}

static PyMethodDef methods[] = {
    {"evalc", (PyCFunction)(void (*)(void))py_evalc, METH_VARARGS | METH_KEYWORDS,
     "evalc(source, variables=None, *, max_steps=10_000_000)\n\nEvaluate one C expression."},
    {"execc", (PyCFunction)(void (*)(void))py_execc, METH_VARARGS | METH_KEYWORDS,
     "execc(source, variables=None, *, max_steps=10_000_000)\n\n"
     "Run C statements. Returns the 'return' value, or a dict of top-level variables."},
    {"custom", (PyCFunction)(void (*)(void))py_custom, METH_VARARGS | METH_KEYWORDS,
     "custom(source, params=(), *, max_steps=10_000_000) -> function"},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef module = {
    PyModuleDef_HEAD_INIT, "_core", "C core of ex_c_use_me", -1, methods,
    NULL, NULL, NULL, NULL
};

PyMODINIT_FUNC PyInit__core(void) {
    PyObject *m = PyModule_Create(&module);
    if (!m) return NULL;
    if (PyModule_AddFunctions(m, op_methods)) { Py_DECREF(m); return NULL; }
    CError = PyErr_NewException("ex_c_use_me.CError", NULL, NULL);
    if (!CError) { Py_DECREF(m); return NULL; }
    Py_INCREF(CError);
    if (PyModule_AddObject(m, "CError", CError)) { Py_DECREF(CError); Py_DECREF(m); return NULL; }
    return m;
}

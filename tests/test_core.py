import random
import unittest

from ex_c_use_me import CError, evalc, execc

LIMIT = 1 << 4095


def trunc_div(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


class CoreTests(unittest.TestCase):
    def test_random_against_python(self):
        rng = random.Random(1)
        for _ in range(3000):
            a = rng.getrandbits(rng.randrange(1, 2040)) * rng.choice([1, -1])
            b = rng.getrandbits(rng.randrange(1, 2040)) * rng.choice([1, -1]) or 7
            v = {"a": a, "b": b}
            q = trunc_div(a, b)
            for src, want in (("a+b", a + b), ("a-b", a - b), ("a*b", a * b),
                              ("a/b", q), ("a%b", a - q * b), ("a&b", a & b),
                              ("a|b", a | b), ("a^b", a ^ b), ("a<b", int(a < b)),
                              ("a>>17", a >> 17), ("a<<33", a << 33)):
                self.assertEqual(evalc(src, v), want, src)

    def test_limits(self):
        self.assertEqual(evalc("x", {"x": LIMIT - 1}), LIMIT - 1)
        self.assertEqual(evalc("x", {"x": -LIMIT}), -LIMIT)
        for src, x in (("x+1", LIMIT - 1), ("x-1", -LIMIT), ("-x", -LIMIT),
                       ("x/-1", -LIMIT), ("x*x", 1 << 2048), ("x", LIMIT)):
            with self.assertRaises(OverflowError, msg=src):
                evalc(src, {"x": x}, bits=4096)

    def test_functions(self):
        import math
        p, m = 3 ** 1000, (1 << 4000) - 159
        self.assertEqual(evalc("powmod(p, p, m)", {"p": p, "m": m}), pow(p, p, m))
        self.assertEqual(evalc("gcd(a, b)", {"a": p * 12, "b": p * 18}), p * 6)
        self.assertEqual(evalc("isqrt(x)", {"x": p * p + 5}), p)
        self.assertEqual(evalc("pow(3, 1000)"), p)
        self.assertEqual(evalc("sqrt(16)"), 4.0)
        self.assertEqual(evalc("max(2, 9) + min(2, 9) + abs(-4)"), 15)
        self.assertAlmostEqual(evalc("atan2(1, 1)"), math.pi / 4)

    def test_statements(self):
        self.assertEqual(execc("bigint f=1; for(int i=2;i<=n;i++) f*=i; return f;",
                               {"n": 200}), __import__("math").factorial(200))
        src = """int s = 0, i = 0;
                 while (1) { i++; if (i > 10) break; if (i % 2) continue; s += i; }
                 do { s++; } while (s < 40);"""
        self.assertEqual(execc(src), {"s": 40, "i": 11})
        self.assertEqual(execc("int x = (int)3.9; double y = x / 2; return y + 0x10;"), 17.0)
        self.assertEqual(evalc("0 && 1/0"), 0)
        self.assertEqual(evalc("1 ? 010 : 0b11"), 8)

    def test_errors(self):
        for src in ("1 +", "foo", "$", "f(1)", "1 2", "(" * 1000 + "1", "1+" * 1000 + "1"):
            with self.assertRaises(CError, msg=src):
                evalc(src)
        with self.assertRaises(CError):
            execc("while (1) {}", max_steps=1000)
        with self.assertRaises(CError):
            execc("{" * 500)
        with self.assertRaises(ZeroDivisionError):
            evalc("1 % 0")
        with self.assertRaises(TypeError):
            evalc("x", {"x": "1"})


if __name__ == "__main__":
    unittest.main()

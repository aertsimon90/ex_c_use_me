# ex_c_use_me

Run C-syntax formulas and code snippets from Python. The engine is written in C:
it parses and executes your source itself, so **no external compiler is needed at
run time**. Integers are signed **4096-bit**.

```bash
pip install ex_c_use_me
```

```python
from ex_c_use_me import evalc, execc

evalc("a*x*x + b*x + c", {"a": 2, "x": 10, "b": 3, "c": 5})   # 235
evalc("pow(2, 4000) % 1000000007")                            # exact big integers
evalc("sqrt(x*x + y*y)", {"x": 3.0, "y": 4.0})                # 5.0

execc("""
    bigint f = 1;
    for (int i = 2; i <= n; i++) f *= i;
    return f;
""", {"n": 500})

execc("int a = 7; int b = a / 2;")                            # {'a': 7, 'b': 3}
```

## API

* `evalc(source, variables=None, *, max_steps=10_000_000)` evaluates one expression.
* `execc(source, variables=None, *, max_steps=10_000_000)` runs statements. It
  returns the `return` value, or a dict of the top-level variables.

## Supported C subset

* Types: `int long short signed bigint` (all 4096-bit), `float double` (both C
  double), `auto`, `const` (accepted, not enforced), casts.
* Operators: arithmetic, comparison, logical, bit, shift, `?:`, assignment,
  compound assignment, `++ --`.
* Statements: `if/else`, `for`, `while`, `do/while`, `break`, `continue`,
  `return`, blocks with C scoping, comments.
* Functions: `abs sqrt isqrt pow powmod gcd min max sin cos tan asin acos atan
  atan2 exp log log2 log10 floor ceil round fabs`.

Not supported: pointers, arrays, strings, structs, user-defined functions,
`unsigned`, `#include`. This is an interpreter for a C subset, not a C compiler,
so it does not run native machine code generated from your source.

## Differences from C

* Overflow raises `OverflowError` instead of wrapping.
* Division by zero (integer or float) raises `ZeroDivisionError`.
* Integer division and `%` truncate toward zero, as in C.
* Python variables keep their type: `int` is integer, `float` is double.
* Runaway loops stop with `CError` after `max_steps`. This limits steps, not
  wall-clock time.

## Building from source

Prebuilt wheels need no compiler. Installing from the source archive needs a C
compiler (MSVC, Clang or GCC).

```bash
pip install .
python -m unittest discover -s tests
```

## License

MIT, aertsimon90

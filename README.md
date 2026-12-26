# ex_c_use_me

Run C-syntax formulas and code snippets from Python. The engine is written in C:
it parses and executes your source itself, so **no external compiler is needed at
run time**. Integers are signed **64 to 8192 bits**: by default they start at 64 bits and grow on overflow.
Pass `bits=64|128|256|512|1024|2048|4096|8192` to fix the width.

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

## Custom functions

Parse once, call many times. Arguments are positional, in `params` order.

```python
from ex_c_use_me import custom
f = custom("a*x*x + b*x + c", ["x", "a", "b", "c"])
f(10, 2, 3, 5)   # 235
```

Pass `array('d')` arguments to evaluate a whole array in C (much faster than a
Python loop). Array mode computes in double (`1/2` is 0.5) and supports
`+ - * /`, `sqrt sin cos exp log abs fabs`. Single calls are not faster than a
plain Python function.

Source containing `;` or `{` runs as statements, like `execc`.

## Native operations

Scalar: `add sub mul div power sqrt sin cos tan exp log`. For ints, the first five
use Python's own integer arithmetic.

Array (inputs are `array('d')` or another buffer of doubles): `vadd vsub vmul vdiv
vhypot dot polyval`. The whole loop runs in C, which is where the speed gain is.

```python
from array import array
from ex_c_use_me import polyval
ys = polyval(array("d", [2, 3, 5]), array("d", range(1_000_000)))
```

## Supported C subset

* Types: `int long short signed bigint` (width set by `bits`), `float double` (both C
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

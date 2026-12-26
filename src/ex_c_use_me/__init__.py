"""ex_c_use_me: run C-syntax formulas and snippets with 64 to 8192-bit integers.

The engine is written in C. No external compiler is called at run time.
"""
from ._core import (CError, evalc, execc, custom,
    add, sub, mul, div, power, sqrt, sin, cos, tan, exp, log, vadd, vsub, vmul, vdiv, vhypot, dot, polyval)

__all__ = ["evalc", "execc", "custom", "CError",
    "add", "sub", "mul", "div", "power", "sqrt", "sin", "cos", "tan", "exp", "log", "vadd", "vsub", "vmul", "vdiv", "vhypot", "dot", "polyval"]
__version__ = "1.5.0"
__author__ = "aertsimon90"

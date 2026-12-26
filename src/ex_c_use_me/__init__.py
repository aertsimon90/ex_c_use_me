"""ex_c_use_me: run C-syntax formulas and snippets with 4096-bit integers.

The engine is written in C. No external compiler is called at run time.
"""
from ._core import CError, evalc, execc

__all__ = ["evalc", "execc", "CError"]
__version__ = "1.0.0"
__author__ = "aertsimon90"

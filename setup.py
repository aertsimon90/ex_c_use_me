import sys
from setuptools import Extension, setup

setup(ext_modules=[Extension(
    "ex_c_use_me._core",
    sources=["src/ex_c_use_me/_core.c"],
    libraries=[] if sys.platform == "win32" else ["m"],
)])

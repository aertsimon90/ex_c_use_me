from typing import Dict, Mapping, Optional, Union

Number = Union[int, float]

class CError(Exception): ...

def evalc(source: str, variables: Optional[Mapping[str, Number]] = ..., *, max_steps: int = ...) -> Number: ...
def execc(source: str, variables: Optional[Mapping[str, Number]] = ..., *, max_steps: int = ...) -> Union[Number, Dict[str, Number]]: ...

__version__: str
__author__: str

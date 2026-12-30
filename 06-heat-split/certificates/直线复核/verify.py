"""Only Python standard library and ../转折复核/bounds.py are needed."""
from line import local
from outside import cover
from endpoints import endpoint
from path import path

if __name__=="__main__":
    errors = local()
    cover()
    endpoint(errors)
    path()
    print("PASS. Segment, both transitions, jump, and the fixed-type path witness.")


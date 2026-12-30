"""Execute both local and global proofs, then enclose one-sided derivatives."""
from transition import local
from cover import cover
from slopes import slopes

if __name__=="__main__":
    local()
    cover()
    slopes()
    print("PASS: one transition, two tied supports and different one-sided slopes.")


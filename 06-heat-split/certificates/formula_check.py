"""Lint Typst 0.15 math attachment trees, including inline math.

A source expression like F_i(x) can accidentally attach the parentheses to i.
This check lists the reviewed intentional cases. It checks typesetting only,
and neither proves any mathematical statements nor checks all notation.
"""
from pathlib import Path
import sys,json
HERE = Path(__file__).resolve().parent

import typst
def formulas(file):
 p=(HERE/file).resolve()
 return [a['body'] for a in json.loads(typst.query(str(p),'math.equation',root=str(p.parents[1] if p.parent.name!='supplement' else p.parents[2])))]
def walk(t):
 if type(t)==dict:
  yield t
  for v in t.values():
   yield from walk(v)
 elif type(t)==list:
  for v in t:yield from walk(v)

def pretty(k):
 if not k:return ""
 if isinstance(k,list):return "".join(map(pretty,k))
 if not isinstance(k,dict):return str(k)
 f=k["func"]
 if "text" in k:return pretty(k['text'])
 if f=="space":return ' '
 if f=="sequence":return pretty(k["children"])
 if f=="primes":return "'"*k.get("count",1)
 if f=="attach":return pretty(k.get('base'))+pretty(k.get("tr"))+("_<"+pretty(k['b'])+">" if 'b' in k else '')+("^<"+pretty(k['t'])+">" if 't' in k else '')
 if f=="frac":return "("+pretty(k["num"])+")/("+pretty(k["denom"])+")"
 if f=="root":return "√("+pretty(k["radicand"])+")"
 if f=="op":return pretty(k.get('text',k.get("body")))
 if f=="h":return " "
 if f=="lr":return pretty(k.get('body'))
 return pretty(k.get("child") or k.get("body")) or f

REVIEWED = {
    "branch.typ": ["max_<h≥0, F'_<h> (1)≥u>", "min_<G(μ)≥y>"],
    "../papers/revision.typ": ["e^<|z_<2>|>"],
    "../papers/supplement/en.typ": ["e^<−α_<i> (z)>","e^<−2(n−2)u>",
                           "q^<−(m−1)>","∑_<j=0>^<min(k,i)>"],
    "../papers/outlet.typ": ["∫_<min(p,g_<i>)>^<max(p,g_<i>)>"]
}


def neighboring_fractions(expr):
    # With F_i (x)/r or 1/L'(t) the call splits at the fraction bar.
    # Flag adjacent subscripted or primed symbols, including plain products,
    # and check those products against a short list of manually read instances.
    for p in walk(expr):
        if p.get("func")!="sequence": continue
        u=[c for c in p["children"] if c["func"]!="space"]
        def candidate(a):
            return (a.get("func")=="attach" and "t" not in a
                    and a["base"].get("func")!="op")
        for a,b in zip(u,u[1:]):
            if ((b["func"]=="frac" and candidate(a)) or
                (a["func"]=="frac" and b["func"]=="lr" and candidate(a["denom"]))):
                yield pretty(a)+pretty(b)


PRODUCTS = {
    "branch.typ": [],
    "../papers/revision.typ":["K_<i>(A_<i>+B_<i>)/(2)"],
    "../papers/supplement/en.typ":["K_<i>(A_<i>+B_<i>)/(2)", "∏_<j>i>(s−u_<j>)/(s+u_<j>)",
      "(1)/(p_<H>)(h,(1+s)/(2s)−E_<H>,m_<L>)", "(1)/(p_<L>)(h,(1−s)/(2s),m_<H>)",
      "δ_<i>(p_<H,i>)/(c)", "δ_<i>(p_<L,i>)/(c)", "z_<1>(z_<2>+z_<3>)/(2)",
      "r_<1>(θ_<n>)/(2)", "k_<i>(r^<2>)/(6)"],
    "../papers/outlet.typ":["A_<+>(1−(A_<+>)/(2))/(1+0.59A_<+>)"],
    "../07_Coherence/note.typ":["∑_<i>(ℓ_<i>^<2>)/(2x_<i>)","∑_<i≥0>(x^<2i>)/(2i+1)","∑_<j>(b_<j>^<2>)/(a_<j>)"]
}

def check(filename, expected):
    math = formulas(filename)
    pairs = [s for e in math for s in neighboring_fractions(e)]
    if sorted(pairs)!=sorted(PRODUCTS[filename]):
        raise ValueError((filename,pairs,PRODUCTS[filename]))
    print("Reviewed",len(pairs),"fraction adjacencies.")
    hits = []
    for expr in math:
        for p in walk(expr):
            if p.get("func")=="attach" and any(k.get("func")=="lr"
                    for key in ("b","t") for k in walk(p.get(key,[]))):
                hits.append(pretty(p))
    if sorted(hits)!=sorted(expected):
        raise ValueError((filename,hits,expected))
    print("PASS",filename,len(math),"equations, reviewed:",hits)
    return len(math)


if __name__=="__main__":
    for bad in ("D_s (h)/s","1/D_s (h)","L'(d)/s","M(z)/M'(z)"):
        trial=json.loads(typst.query(("$"+bad+"$").encode(),"math.equation"))[0]["body"]
        assert any(neighboring_fractions(trial)),bad
    if (HERE.parent/"07_Coherence"/"note.typ").is_file():
        REVIEWED["../07_Coherence/note.typ"]=[]
    print("Checked",sum(check(s,a) for s,a in REVIEWED.items()),"math nodes.")

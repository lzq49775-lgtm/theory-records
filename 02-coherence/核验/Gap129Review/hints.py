"""Read split choices and witnesses from temporary instrumented copies of the C++ search."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
from hashlib import sha256
from geometry import ROOT,SRC,check

def insert(s,where,replacement):
    check(s.count(where)==1,where)
    return s.replace(where,replacement)

def paired(s):
    s=insert(s,'struct Check {','struct Check { std::ostringstream hint;')
    s=insert(s,'margin=min(margin,gap);', '''
        hint << " " << J.l << " " << p.l << " " << g.l << " "
             << ((o.ratio>0 && !a.ext)?proposal(o.ratio).l:0);
        margin=min(margin,gap);''')
    s=insert(s,'nodes++;maxdepth=', 'hint.str("");hint.clear(); nodes++;maxdepth=')
    s=insert(s,'-cap).l>=0)return;', '''-cap).l>=0){cout<<"H X\\n";return;}''')
    s=insert(s,'accepted++;return;', '''cout<<"H A"<<hint.str()<<"\\n";accepted++;return;''')
    s=insert(s,'x.h=m;z.l=m;', '''cout<<"H S "<<(&x==&left.v?0:(&x==&left.y?1:2))<<" "<<m<<"\\n";x.h=m;z.l=m;''')
    s=insert(s,'visit(a);','''cout<<"H R "<<n<<" "<<a.low<<" "<<a.high<<" "<<a.v.l<<" "<<a.v.h
                <<" "<<a.offset<<" "<<a.ext<<" "<<a.eta<<"\\n";visit(a);''')
    return s

def exterior(s):
    s=insert(s,'struct Cover {','struct Cover { std::ostringstream hint;')
    s=insert(s,'margin=min(margin,gap);','''hint<<" "<<int(ext)<<" "<<to<<" "<<J.l<<" "<<q.l
            <<" "<<proposal(y0).l<<" "<<(ext?proposal(y1).l:0);
        margin=min(margin,gap);''')
    s=insert(s,'++calls;','''hint.str("");hint.clear();++calls;''')
    for old in ('if(l[1]>h[1]||l[0]>h[0])return;',
                'if(l[a]>h[a])return;', 'if(T.l>=cap.h)return;'):
        s=insert(s,old,old[:-7]+'''{cout<<"H X\\n";return;}''')
    s=insert(s,'if(ok){leaves++;','''if(ok){
            cout<<"H A"; for(auto x:l)cout<<" "<<x; for(auto x:h)cout<<" "<<x;
            cout<<" "<<T.l<<hint.str()<<"\\n";leaves++;''')
    s=insert(s,'visit(left,depth+1);','''cout<<"H S "<<j<<" "<<right.l[j]<<"\\n";
        visit(left,depth+1);''')
    return s

def tree(name):
    with TemporaryDirectory(dir=ROOT) as tmp:
        folder=Path(tmp)
        header=(SRC.parent/'TenState'/'interval.hpp').read_bytes()
        src=(SRC/(name+'.cpp')).read_bytes()
        params=(SRC/'params.txt').read_bytes()
        for label,content in [(name,src),('interval.hpp',header),('params.txt',params)]:
            print(label,sha256(content).hexdigest(),flush=True)
        (folder/'interval.hpp').write_bytes(header)
        (folder/'params.txt').write_bytes(params)
        code=src.decode('utf-8-sig').replace('\r\n','\n')
        code=insert(code,'#include "../TenState/interval.hpp"','#include <sstream>\n#include "interval.hpp"')
        code=(paired if name=='paired' else exterior)(code)
        (folder/'hints.cpp').write_text(code,encoding='utf8')
        run(['g++','-std=c++17','-O3','-Wall','-Wextra','-ftrapv','-save-temps=obj',
             'hints.cpp','-o','hints.exe'],cwd=folder,check=True)
        res=run([str(folder/'hints.exe')],cwd=folder,check=True,stdout=PIPE)
    rows=res.stdout.decode('ascii').splitlines()
    for row in rows:
        if not row.startswith('H '):print(row,flush=True)
    for row in rows:
        if row.startswith('H '):
            fields=row.split()
            yield fields[1],list(map(int,fields[2:]))

if __name__=='__main__':
    from collections import Counter
    for name in ('paired','exterior'):
        print(Counter((k,len(v)) for k,v in tree(name)))

# Independent finite check; not a universal proof.
def step(x):
    z=3*x+1
    p=(z & -z).bit_length()-1
    return z>>p,p

def check(A=2048, M=3):
    records={m:[] for m in range(1,M+1)}
    for a in range(1,A+1):
        x=(1<<a)+1
        m=0; n=0
        while x>1:
            x,p=step(x); n+=1; m+=p!=2
            if m>M or x==1: break
            z=x-1
            if z & (z-1)==0:
                records[m].append((a,z.bit_length()-1,n))
    for m, rows in records.items():
        print('exact mismatches',m,'hits',len(rows),'max steps',max((r[2] for r in rows),default=0),'records',rows if len(rows)<30 else sorted(rows,key=lambda r:r[2])[-10:])
    assert records[1]==[(1,2,1),(4,2,2)]
if __name__=='__main__': check()

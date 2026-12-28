import math
H={1:1.58903,2:1.77135,3:1.52180,4:1.35822,6:1.23775,8:1.20304,12:1.18127}
def fl(k,b):
    s=0
    for i in range(3):
        a,c=[b[j] for j in range(3) if j!=i]; x=k/2*(2*math.pi)**2*b[i]/(a*c); s+=math.log(sum(math.exp(-x*m*m) for m in range(-60,61)))
    return s
def D(k,L): return math.log(2*math.pi*k)+H[L]-math.log(L)+2*fl(k,(L,2*L,2*L))-fl(k,(2*L,)*3)
if __name__=="__main__":
    for L in (2,3,4,6,8): print(L,[ (k,round(D(k,L),3)) for k in (1,2,3,4,5,6,8)])

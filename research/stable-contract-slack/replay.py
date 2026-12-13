"""Independent finite controls for stable-contract slack and assumption failures."""
from itertools import product


def require(ok):
    if not ok:
        raise ValueError("replay failed")


def balance(x, y, p, q):
    common_accept = len((p & q) - x)
    deficits = (len((y - x) - (p | q)), len(x - p), len(x - q),
                len(p) - len(y), len(q) - len(y))
    require(2*len(x)+common_accept == len(y)+len(x & y)+sum(deficits))
    return deficits


def market(left, right, x, y):
    p, q = left(x | y), right(x | y)
    require(left(x) == right(x) == x and left(y) == right(y) == y)
    masked = y - x
    require(all(not (z in left(x | {z}) and z in right(x | {z})) for z in masked))
    return balance(x, y, p, q)


def responsive(groups):
    def choice(menu):
        return {next(a for a in g if a in menu) for g in groups if any(a in menu for a in g)}
    return choice


# Old 0 versus new 1 and 2: edges 1 and 2 share a different incumbent endpoint.
require(market(responsive([[0,1], [2]]), responsive([[0,2], [1]]), {0}, {1,2}) == (0,0,0,0,0))
# Parallel contracts, both sides decline the entrant.
require(market(responsive([[0,1]]), responsive([[0,1]]), {0}, {1}) == (1,0,0,0,0))
# A unilateral offer would be accepted by the unconstrained side.
require(market(responsive([[0,1]]), responsive([[0],[1]]), {0}, {1}) == (0,0,0,0,1))
require(market(responsive([[0],[1]]), responsive([[0,1]]), {0}, {1}) == (0,0,0,1,0))
# Published note's abandonment example; reverse the roles to isolate the other term.
buyer = responsive([[2,0],[1,4],[3]])
seller = responsive([[0,3],[1,2],[4]])
require(market(buyer,seller,{0,1},{2,3,4}) == (0,1,0,0,0))
require(market(seller,buyer,{0,1},{2,3,4}) == (0,0,1,0,0))

tested = 0
for slots in product(range(13),repeat=4):
    # Per element, 0 is outside X∪Y; the remaining states are the
    # three nonempty memberships in X,Y crossed with the four P,Q states.
    x,y,p,q = ({i for i,j in enumerate(slots) if j and pred(j-1)}
               for pred in (lambda k:k//4 in (0,2), lambda k:k//4 in (1,2),
                            lambda k:k%4&1, lambda k:k%4&2))
    balance(x,y,p,q)
    tested += 1

for m in range(2,8):
    opts=[{j for j in range(m+1) if i>>j&1} for i in range(1<<(m+1))]
    old={0}; new=set(range(1,m+1))
    def parity(menu, sign):
        cs=[s for s in opts if s<=menu]
        def key(s):
            k=len(s-{0})
            return (0 in s, k + sign*(-1)**k if 0 in s else k,
                    sum(1<<j for j in s))
        return max(cs,key=key)
    l={frozenset(s):parity(s,1) for s in opts}
    r={frozenset(s):parity(s,-1) for s in opts}
    for choice in (l,r):
        require(choice[frozenset(old)]==old and choice[frozenset(new)]==new)
        require(all(len(choice[frozenset(a)])<=len(choice[frozenset(b)])
                    for a in opts for b in opts if a<=b))
    require(any((choice[frozenset(b)] & a) - choice[frozenset(a)]
                    for choice in (l,r) for a in opts for b in opts if a<=b))
    require(all(not (z<=l[frozenset(old|z)] and z<=r[frozenset(old|z)])
                for z in opts if z and z<=new))
    def priority(menu):
        return {0} if 0 in menu else set(menu)
    require(all(not ((priority(b)&a)-priority(a)) for a in opts for b in opts if a<=b))
    require(len(priority(old|new))<len(priority(new)))
    require(all(not z<=priority(old|z) for z in opts if z and z<=new))
print(f"{tested} signed identity fixtures; five single-slack examples; sharpness and six assumption controls.")

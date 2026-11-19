import sys, random; sys.path.insert(0, 'tools'); import cert2lean as c
HDR = "import N5Far.Main\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nopen N5Far\n\n"
def nw(n): return sum(1 if s[0] == 'u' else len(s[5]) if s[0] == 'b' else 0 for s in n.steps)
def emit(cert, tag, picks):
    rid, root = c.load(cert); ns = list(c.walk(root)); out = []
    for kind, k, seed in picks:
        if kind == 'X': pool = [n for n in ns if n.kind == 'A' and n.end[0] == 'X']
        elif kind == 'K': pool = [n for n in ns if n.kind == 'K']
        else: pool = [n for n in ns if n.nodes == k and all(m.end[0] != 'U' for m in c.walk(n) if m.kind == 'A')]
        random.seed(seed); n = random.choice(pool)
        name = f"{tag}_{kind}{seed}"
        info = f"-- {cert.split('/')[-1]} {kind} nodes={n.nodes} witnesses={sum(nw(m) for m in c.walk(n) if m.kind=='A')} south={n.south}\n"
        open(f"demo/{name}.lean", 'w').write(HDR + info + c.leaf_theorem(name, n))
        out.append(name)
    print(" ".join(out))
emit(sys.argv[1], sys.argv[2], [tuple(x.split(':')[0:1]) + (int(x.split(':')[1]), int(x.split(':')[2])) for x in sys.argv[3:]])

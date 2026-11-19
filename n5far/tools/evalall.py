import sys; sys.path.insert(0, 'tools'); import cert2lean as c
cert, out, lim = sys.argv[1], sys.argv[2], int(sys.argv[3])
rid, root = c.load(cert); ns = list(c.walk(root))
L = ["import N5Far.Main", "open N5Far", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000"]
items = []
for k, n in enumerate(ns):
    if n.kind == 'K' or (n.kind == 'A' and n.end[0] == 'X'):
        s = "true" if n.south else "false"
        # leaf check only: for A-leaves the node itself; K leaves
        items.append(f'def t{len(items)} : String × Bool := ("{n.kind}{n.r if n.kind=="K" else ""}{"s" if n.south else ""}", chkWith inCollar killOK {s} {c.lbox(n.box)} {c.ldom(n.dom)} {c.lterm(n)})')
    if len(items) >= lim: break
L.append("\n".join(items)); L.append("def res : List (String × Bool) := [" + ", ".join(f"t{i}" for i in range(len(items))) + "]")
L.append('#eval (res.filter (·.2)).length')
L.append('#eval res.length')
L.append('#eval (res.filter (fun p => !p.2)).map (·.1) |>.take 40')
open(out, 'w').write("\n".join(L) + "\n")
with open(out, 'a') as f:
    for cat in ["A", "As", "K1", "K2", "K3", "K4", "K1s", "K2s", "K3s", "K4s"]:
        f.write(f'#eval ("{cat}", (res.filter (fun p => p.1 == "{cat}" && p.2)).length, (res.filter (·.1 == "{cat}")).length)\n')

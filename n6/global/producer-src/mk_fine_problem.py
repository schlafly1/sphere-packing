import hashlib
raw = open('data/fine/tab_fine_v1.refine', 'rb').read(); k = raw.rindex(b'# sha256 '); sha = raw[k + 9:].strip().decode(); assert hashlib.sha256(raw[:k]).hexdigest() == sha
L = open('data/near25/n6_w25.problem').read().split('\n'); i = [n for n, l in enumerate(L) if l.startswith('table ')][0]
L.insert(i + 1, 'refine %s 4800 4800 4' % sha); open('data/fine/n6_w25_fine.problem', 'w').write('\n'.join(L)); print(L[i + 1])

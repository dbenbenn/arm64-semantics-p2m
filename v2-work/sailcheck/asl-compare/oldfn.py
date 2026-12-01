import re, sys, os
S = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'dl', 'src', 'sail-arm', 'arm-v9.4-a', 'src', '')
for f in ['v8_base.sail','builtins.sail','prelude.sail']:
    src = open(S+f, encoding='latin-1').read().split('\n')
    for i,l in enumerate(src):
        m = re.match(r'function (\w+)', l)
        if m and m.group(1) in sys.argv[1:]:
            j=i
            while not src[j].startswith('}') and not (j==i and l.rstrip().endswith('}')): j+=1
            print('### OLD %s:%d'%(f,i+1)); print('\n'.join(src[i:j+1])); print()

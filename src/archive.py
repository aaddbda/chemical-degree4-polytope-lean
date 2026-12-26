"""Stream or compare the full integer vectors in counts.csv order."""
import sys,gzip,csv,subprocess
mode=sys.argv[1];assert mode in ('write','check')
fh=open(sys.argv[3],'wb' if mode=='write' else 'rb')
with fh,gzip.GzipFile(filename='',fileobj=fh,mode=('wb' if mode=='write' else 'rb'),mtime=0,compresslevel=5) as buf:
    total=0
    for row in csv.DictReader(open('data/fast/counts.csv')):
        k,n=row['k'],row['n']
        data=subprocess.check_output([sys.argv[2],n,k])
        assert data.count(b'\n')==int(row['count'])
        header=f"# k={k} n={n} count={row['count']}\n".encode()
        if mode=='write':buf.write(header+data)
        else:assert buf.read(len(header)+len(data))==header+data
        total+=int(row['count'])
    if mode=='check':assert not buf.read(1)
    print('archived vectors',total)

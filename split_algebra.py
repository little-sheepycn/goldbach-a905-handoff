import pathlib
D = pathlib.Path("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8")
L = (D/"AlgebraAll.lean").read_text().split("\n")
def find(a):
    for i,l in enumerate(L):
        if l.startswith(a): return i+1
    raise SystemExit(a)
a1, b1 = find("namespace SmallModAP.Cyclo30"), find("end SmallModAP.Plans30")
b2, c2 = find("namespace SmallModAP.FactorCyclo30"), find("end SmallModAP.FactorCyclo30")
c3, d3 = find("namespace SmallModAP.TraceTables30"), find("end SmallModAP.TraceIdentities30")
head = "import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra\nimport Conjectures.Cuts.Taska9051c7eb801df007d777fa8.CycloAlg\nimport Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll\n"
def seg(x,y): return "\n".join(L[x-1:y])
(D/"AlgebraCyclo.lean").write_text(head+"\n"+seg(a1,b1)+"\n")
(D/"AlgebraFactor.lean").write_text("import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraCyclo\n\n"+seg(b2,c2)+"\n")
(D/"AlgebraTrace.lean").write_text("import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraFactor\n\n"+seg(c3,d3)+"\n")
(D/"AlgebraAll.lean").write_text("import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraCyclo\nimport Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraFactor\nimport Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraTrace\n")
print("split ok")

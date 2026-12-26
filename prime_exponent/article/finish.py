from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter
doc=PdfReader("proof.pdf")
c=Canvas('headers.pdf',pagesize=(612,792))
for i in range(len(doc.pages)):
    c.setFillColor(HexColor("#006E69"))
    c.setFont("Helvetica-Bold",9)
    c.drawString(61,751,"INTEGER SHIFTS     /     PROBABILITY")
    c.drawRightString(551,751,"THE PRIME FAMILY     /     LEAN 4")
    c.setStrokeColor(HexColor("#a0bfbd"))
    c.setLineWidth(.55)
    c.line(61,741,551,741)
    c.line(61,51,551,51)
    c.setFillColor(HexColor("#35536b"))
    c.setFont("Helvetica",9)
    c.drawString(61,35,"Simultaneous residue collection")
    c.drawRightString(551,35,f"{i+1}   /   {len(doc.pages)}")
    c.showPage()
c.save()
out=PdfWriter()
for page,head in zip(doc.pages,PdfReader("headers.pdf").pages):
    page.merge_page(head)
    out.add_page(page)
out.add_metadata({'/Title':'The first two primes and the cube-root delay'})
out.write('../prime-equivalence.pdf')

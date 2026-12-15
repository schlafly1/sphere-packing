# Copyright (c) 2026 Roger Schlafly. Apache-2.0.

def fan2(c): return (4*c**2-c-1)/(c+1)
def fan3(c): return c*(9*c**2-2*c-3)/(c+1)**2
def fan4(c): return (16*c**4-7*c**3-5*c**2+3*c+1)/(c+1)**3
def gram8():
    a = -(57*c**4-498*c**3-196*c**2+98*c+43)/(1537*c**4+914*c**3+96*c**2+62*c+31)
    b = -fan2(c)
    d = -(c-1)*(13*c**3+3*c**2-3*c-1)/(2*c*(c+1)*(3*c+1))
    e = c*(31*c**3+11*c**2-7*c-3)/((c+1)**2*(3*c+1))
    f = (1537*c**5+419*c**4-582*c**3-186*c**2+29*c+15)/(8*(65*c**3+31*c**2-4*c-2))
    h = (1537*c**5-51*c**4-1020*c**3-284*c**2+75*c+31)/(2*(5*c+3)*(35*c**2+10*c-1))
    j = -fan3(c); k = fan4(c)
    return sp.Matrix([[1,a,a,c,c,c,-c,-d],[a,1,-c,c,-c,d,a,-c],[a,-c,1,-c,c,c,f,-j],[c,c,-c,1,b,-b,-c,b],
        [c,-c,c,b,1,e,h,k],[c,d,c,-b,e,1,j,-c],[-c,a,f,-c,h,j,1,-c],[-d,-c,-j,b,k,-c,-c,1]])
def gram9a():
    a=(13*c**2-4*c-3)/2; b=(13*c**2-6*c-1)/2
    return sp.Matrix([[1,-c,-a,-c,a,c,-c,-c,-a],[-c,1,c,c,a,-c,a,a,-c],[-a,c,1,c,c,a,-c,-a,-c],[-c,c,c,1,c,-a,-a,c,-a],
      [a,a,c,c,1,c,-c,b,a],[c,-c,a,-a,c,1,-c,a,b],[-c,a,-c,-a,-c,-c,1,b,b],[-c,a,-a,c,b,a,b,1,c],[-a,-c,-c,-a,a,b,b,c,1]])
def gram9b():
    a=(13*c**2-4*c-3)/2; b=(13*c**2-6*c-1)/2
    return sp.Matrix([[1,c,c,c,a,b,a,b,b],[c,1,a,c,c,c,-a,-b,-a],[c,a,1,-a,-c,b,c,c,a],[c,c,-a,1,c,-a,-c,a,c],
      [a,c,-c,c,1,a,-c,-c,a],[b,c,b,-a,a,1,c,-b,-c],[a,-a,c,-c,-c,c,1,a,-c],[b,-b,c,a,-c,-b,a,1,c],[b,-a,a,c,a,-c,-c,c,1]])

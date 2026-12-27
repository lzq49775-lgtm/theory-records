import Conductivity

/-! Explicit certificate scope for arbitrary primitive pairs, step laws
and C¹ conductivity laws. -/
open Diode

#check Bands.Response.represent
#check Bands.Response.rayleigh
#check Bands.Response.accessible
#check Bands.Response.label_bound
#check Bands.Alternating.all_budgets
#check Bands.Wide.exact_curve
#check Bands.Wide.half
#check Bands.Quintic.certified
#check Bands.Quintic.exact_curve

#print axioms Bands.Sized.integrated
#print axioms Bands.Response.represent
#print axioms Bands.Response.balance
#print axioms Bands.Response.capacity
#print axioms Bands.Response.rayleigh
#print axioms Bands.Response.thomson
#print axioms Bands.Response.insulated
#print axioms Bands.Response.short_crossing
#print axioms Bands.Response.accessible
#print axioms Bands.Response.label_bound
#print axioms Bands.Alternating.coordinate
#print axioms Bands.Alternating.bound
#print axioms Bands.Alternating.upper_active
#print axioms Bands.Alternating.at_active
#print axioms Bands.Alternating.estimates
#print axioms Bands.Alternating.graph_cap
#print axioms Bands.Alternating.prefix_chain
#print axioms Bands.Alternating.small_chain
#print axioms Bands.Alternating.long_chain
#print axioms Bands.Alternating.witness
#print axioms Bands.Alternating.all_budgets
#print axioms Bands.Wide.exact_curve
#print axioms Bands.Wide.half
#print axioms Bands.Quintic.monotone
#print axioms Bands.Quintic.endpoint
#print axioms Bands.Quintic.ramp_deriv
#print axioms Bands.Quintic.slope_deriv
#print axioms Bands.Quintic.K_deriv
#print axioms Bands.Quintic.law_smooth
#print axioms Bands.Quintic.certified
#print axioms Bands.Quintic.exact_curve


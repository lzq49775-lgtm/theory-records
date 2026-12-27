import Plateau

/-! Independent audit of the additive rod-shortage estimate and its consequences. -/
open Diode

#check Bands.Pattern.missing
#check Bands.budget_curve
#check Bands.half_budget
#check Bands.near_full
#check Bands.exact_short
#check Bands.exact_half
#check Bands.plateau

#print axioms Bands.Pattern.Pays.many
#print axioms Bands.Pattern.coverCost
#print axioms Bands.Pattern.multi
#print axioms Bands.Pattern.penalise
#print axioms Bands.Pattern.deficitForward
#print axioms Bands.Pattern.missing
#print axioms Bands.familyCost
#print axioms Bands.budget_curve
#print axioms Bands.half_budget
#print axioms Bands.near_full

#print axioms Bands.Pattern.tally
#print axioms Bands.Pattern.branchLoss
#print axioms Bands.sp_curve
#print axioms Bands.Short.central
#print axioms Bands.Short.attain
#print axioms Bands.exact_short
#print axioms Bands.exact_half
#print axioms Bands.Short.skew_sum
#print axioms Bands.Short.count
#print axioms Bands.plateau

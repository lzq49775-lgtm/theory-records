import Results
import Witness
import Trial
import Reject
import TwoLaws
import TwoBand
import DoubleGain
import Ceiling
import Cascade
import Sharp
import RodSharp
import Fewer
import Robust
import CriticalTable
import EqualTable

/-! Public theorem statements and their transitive dependencies on axioms. -/
open Diode

#check Bands.sharp_even
#check Bands.sharp_rods
#check Bands.weak_contrast
#check Bands.sharp_budget
#check Bands.five_rods
#check Bands.Envelope.compress
#check Smooth.robust
#check Bands.Table.limit
#check Bands.Table.sharp
#check benchmark_critical
#check benchmark_equal
#check Family.sp_ratio
#check Family.sp_exact
#check Family.pair_ratio
#check Family.explicit_gain
#check DoubleGain.factor_two
#check DoubleGain.arbitrarily_close
#check Ceiling.sharp_factor
#check Cascade.estimate
#check Cascade.near
#check Cascade.unbounded
#check TwoLaws.separation
#check TwoBand.upper
#check TwoBand.attained

#print axioms Bands.sharp_even
#print axioms Bands.sharp_rods
#print axioms Bands.Envelope.compress
#print axioms Bands.Envelope.ceiling
#print axioms Bands.Sized.built
#print axioms SP.physical
#print axioms Bands.optimal_size
#print axioms Bands.graph_size
#print axioms Bands.Pattern.fewer
#print axioms Bands.sharp_budget
#print axioms Bands.five_rods
#print axioms Smooth.bilayer
#print axioms Smooth.Perturbed.sp
#print axioms Smooth.Perturbed.pairs
#print axioms Smooth.nominal
#print axioms Smooth.integrate
#print axioms Smooth.cuts
#print axioms Smooth.robust
#print axioms Bands.weak_contrast
#print axioms Bands.Table.compact
#print axioms Bands.Sized.tight
#print axioms Bands.Pattern.optimal
#print axioms Bands.Pattern.necessary
#print axioms Bands.Table.limit
#print axioms Bands.Table.sharp
#print axioms Bands.Table.even_limit
#print axioms Cascade.same
#print axioms Cascade.optimum
#print axioms Cascade.actual
#print axioms benchmark_critical
#print axioms benchmark_equal
#print axioms Family.sp_ratio
#print axioms Family.sp_exact
#print axioms Family.pair_ratio
#print axioms Family.explicit_gain
#print axioms Family.separation
#print axioms DoubleGain.factor_two
#print axioms DoubleGain.arbitrarily_close
#print axioms Ceiling.universal
#print axioms Ceiling.sharp_factor
#print axioms Cascade.optimalSP
#print axioms Cascade.network
#print axioms Cascade.estimate
#print axioms Cascade.near
#print axioms Cascade.unbounded
#print axioms TwoLaws.sp_max
#print axioms TwoLaws.sp_exact
#print axioms TwoLaws.separation
#print axioms TwoBand.upper
#print axioms TwoBand.attained
#print axioms Reject.ledger_control
#print axioms Reject.sweep_control
#print axioms trial_lower
#print axioms trial_upper
#print axioms Fan.outperforms
#print axioms Bridge.outperforms
#print axioms EqualBridge.outperforms
#print axioms CriticalTable.upper
#print axioms EqualTable.upper
#print axioms CriticalLadder.checked
#print axioms EqualLadder.checked
#print axioms CriticalCubic.upper
#print axioms EqualCubic.upper


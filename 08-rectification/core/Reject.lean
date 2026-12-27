import Border
import Ledger

/-! Tiny negative controls. These use small, intentionally inconsistent
inputs, without modifying any of the certificates under audit. -/

namespace Diode.Reject
open Ledger Material Cubic

private def e : Ledger.Edge := ⟨⟨0,21⟩,⟨21,0⟩,A,3,3⟩
private def first : List Packet := [⟨⟨0,21⟩,3,3⟩]
private def last : List Packet := [⟨⟨21,0⟩,3,3⟩]

theorem ledger_control :
    verified 16 17 1 21 first [e] last = true ∧
    verified 16 17 1 21 first [{e with r := 4}] last = false ∧
    verified 16 17 1 21 first [e,e] last = false := by decide +kernel

private def good : Facet :=
  ⟨⟨0,0,⟨0,0⟩⟩,⟨0,3,⟨0,-3⟩⟩,⟨3,0,⟨-3,0⟩⟩,
   ⟨0,-1⟩,⟨0,-2⟩,⟨-1,0⟩,⟨-2,0⟩,⟨-1,-2⟩,⟨-2,-1⟩,⟨-1,-1⟩⟩
private def beginF : Front := ⟨[],good.A,[good.AC]⟩
private def endF : Front := ⟨[],good.A,[good.AB,good.BC]⟩

theorem sweep_control :
    run 16 17 beginF [.up good] = some endF ∧
    run 16 17 beginF [.up {good with mid := ⟨123,456⟩}] = none ∧
    run 16 17 beginF [.down good] = none ∧
    run 16 17 beginF [.up good,.up good] = none ∧
    run 1 2 beginF [.up good] = none := by decide +kernel

end Diode.Reject


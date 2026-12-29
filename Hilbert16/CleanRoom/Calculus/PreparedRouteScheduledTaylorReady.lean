import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
/-! # The input bounds for the chronological replay -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

variable {U : ScheduledPreparedEndpoint source} {used : Set (Space U.m)}

namespace ScheduledTaylorAlignment

variable {L : ScheduledTaylorLeaves U D ν used}
  {S : ScheduledBatch D.chain v} {G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r}
  {axis : Fin D.n} {extra : ℕ}
  (A₀ : ScheduledTaylorAlignment L S G axis extra)
  (index : ScheduledTaylorLeaves.Index U used → Fin t)

variable [Finite ↥used]

/-- Every stored field and every corrected power has the required
bound against the corresponding solved center operand. The order
profile was fixed before choosing the common input budget.
Source: `05-elimination.tex:264–281,307–332,383–400`. -/
def ready (formation : ScheduledPreparedFormationOn source)
    (form : ScheduledRatio r) (center : D.b axis = 0)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
    (budget : ℕ) (operand : ∀ i, v (index i) = reverseTaylor (Fin.castAdd D.k axis)
      ((L.operand i).depth budget) (value D.slots (L.operand i).base)) :
    (A₀.pair index).Ready extra (ScheduledTaylorOperand.profile L.operand) budget used := by
  have cmp := ScheduledTaylorOperand.comparisons L.operand S G index formation A₀.uncut form
    A₀.positive axis center coordinate budget operand
  refine ⟨A₀.size, A₀.shift, G.graph, A₀.names index, fun _ => trivial, ?_, ?_⟩
  · intro γ h
    rw [A₀.power_formula index γ h]
    exact (cmp (.inr ⟨γ, h⟩)).1
  intro j a le
  have good := G.uncut (S.uncut A₀.uncut)
  have strict := S.width_pos G A₀.positive
  constructor
  · intro i
    obtain ⟨close, grow⟩ := (cmp (.inl i)).2 j a le
    have same := A₀.slots i
    exact ⟨close.congr good strict (same.mono fun _ eq => ⟨EventuallyEq.rfl, eq⟩),
      grow.congr good strict same⟩
  · intro γ h
    rw [A₀.power_formula index γ h]
    let name : ↥used := ⟨γ, h⟩
    obtain ⟨close, grow⟩ := (cmp (.inr name)).2 j a le
    rw [L.power_read name] at close grow
    have same := A₀.powers γ h
    exact ⟨close.congr good strict (same.mono fun _ eq => ⟨EventuallyEq.rfl, eq⟩),
      grow.congr good strict same⟩

end ScheduledTaylorAlignment
end Hilbert16.CleanRoom.Route

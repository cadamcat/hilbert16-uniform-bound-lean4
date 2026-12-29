import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.TerminalNegativeJet
/-! # The deleted children at the last band

At the last band the deleted children of the zero prefix are terminal: their raws are their coefficients, which are zero
germs in a positive packet, so on a working request whose larger room lies in the coefficient domains of the finitely
many negative terminal children of the zero prefixes, every jet of every deleted child vanishes at the points where the
response covers its demands (`CoreConfiguration.exists_level_last`). So the decay of the deleted children is needed only
at the bands before the last (`ChildDecaySubsequencesBelowLast`): along a sequence of points, either infinitely many lie
at bands before the last, and a subsequence of them is read by the decay, or eventually all lie at the last band, where
the deleted children vanish (`negativeSequencesWith_of_belowLast`). The room of the replies lies in those coefficient
domains (`negativeCoreAsked_of_belowLast`). With one band nothing is left (`negativeDecayBelowLast_of_one`).
Source: `04-calculus.tex:95–109,494–537,569–586`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- The exponent of the terminal child of the zero prefix of the last band is the zero vector followed by the child. -/
theorem terminalExponent_child_last {d : ℕ} (π : Space (Fin.last d).val) (hπ : π = 0) (a : ℝ)
    (h : (PacketLabel.child (Fin.last d) π a).1 = Fin.last (d + 1)) :
    (PacketLabel.child (Fin.last d) π a).terminalExponent h = Fin.snoc (0 : Space d) a := by
  subst hπ
  rfl

/-- For each configuration there is a level from which, at its points ready at that level at the last band, the deleted
children vanish, when the larger room of its working request lies in the coefficient domains of the negative terminal
children of the zero prefixes: the response covers the child domains of the plan there, and in a positive packet the
coefficient of a negative terminal child is a zero germ. Source: `04-calculus.tex:95–109,494–537,569–586`. -/
theorem CoreConfiguration.exists_level_last (c : CoreConfiguration D continuation room words)
    (positive : C.tree.array.IsPositive) {T : Set (ComplexSpace n)}
    (fitsT : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
      ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
        T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ p : c.Point,
      ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) p.i p.z → p.t.band.val + 1 = m →
        (D.plan c.Q).working.ordinary.larger ⊆ T → c.Bound 0 p := by
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := far') common'
  refine ⟨⌈q₁⌉₊, fun q hq p target last inT => ?_⟩
  have hqr : q₁ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have fwd : ForwardTarget c.A far' p.i p.z :=
    ⟨target.1, target.2.1, hq₁ q hqr _ _ target.2.2⟩
  have covered := cover p.i p.z fwd
  unfold CoreConfiguration.Bound
  rw [zero_mul]
  refine le_of_eq (Finset.sum_eq_zero fun a ha => ?_)
  obtain ⟨term, negative⟩ := Finset.mem_filter.mp ha
  have here : p.z ∈ (c.O.evaluation p.i).domain p.t.sign (PacketLabel.child p.t.band p.t.prefixValues a) :=
    covered.1 _ _ (Or.inr ⟨_, (D.plan c.Q).child_use p.t p.ht a term, rfl, rfl, rfl,
      Or.inr (Or.inl ⟨rfl, rfl⟩), p.hz⟩)
  have child : a ∈ C.tree.children p.t.sign p.t.band p.t.prefixValues :=
    (((D.plan c.Q).truncation p.t p.ht).exact_terms a).mp term |>.1
  have terminal : (PacketLabel.child p.t.band p.t.prefixValues a).1 = Fin.last m := Fin.ext last
  have inDomain := inT.trans (fitsT p.t.sign p.t.band p.t.prefixValues a p.zero child negative terminal)
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have lastBand : p.t.band = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
  have fits : (D.plan c.Q).working.ordinary.larger ⊆ (C.coefficient p.t.sign (Fin.snoc (0 : Space d) a)).domain := by
    obtain ⟨i, t, ht, sel, zero, word, hword, z, hz⟩ := p
    obtain ⟨sign, band, α, budget⟩ := t
    change band = Fin.last d at lastBand
    subst lastBand
    change α = 0 at zero
    have e := terminalExponent_child_last α zero a terminal
    rw [e] at inDomain
    exact inDomain
  exact norm_eq_zero.mpr (terminalNegativeChild_jet_eq_zero positive (D.plan c.Q) (c.O.evaluation p.i) p.t p.ht
    lastBand p.zero a term negative fits p.word p.hz here)

end Hilbert16.CleanRoom

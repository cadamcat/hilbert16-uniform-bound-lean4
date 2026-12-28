import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-! # Endpoint-complete covers of coupled angular domains -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every strict pure-piece point is in its endpoint-complete piece. -/
theorem coupledInterior_subset_closed (G : AngularGeometry P) (sign : Bool) (j p : Fin m) :
    coupledInterior G sign j p ⊆ coupledClosedInterior G sign j p := by
  intro z hz
  exact ⟨hz.1, fun h => (hz.2.1 h).le, fun h => (hz.2.2 h).le⟩

/-- Every actual coupled-domain point is either in a closed pure piece or
in an open interpolation collar, including both collar endpoints.
Source: 03-separation.tex:270–294. -/
theorem coupled_domain_closed_cover (G : AngularGeometry P) (sign : Bool) (p : Fin m)
    (z : ℂ) (hz : z ∈ coupledDomain G sign p) :
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior G sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar := by
  classical
  by_cases hcollar : ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar
  · exact Or.inr hcollar
  apply Or.inl
  obtain ⟨j, hj, hroom, hstop⟩ := hz
  have hcommon : G.commonStart < z.re := by
    simpa only [G.common_start] using hroom.1
  refine ⟨j, hj, hroom, ?_, ?_⟩
  · intro hpositive
    let previous : Fin m := ⟨j.val - 1, by omega⟩
    have hprevious : previous < j := by change previous.val < j.val; dsimp [previous]; omega
    have hstart : (G.room sign previous).start < z.re := by
      simpa only [G.common_start] using hcommon
    have hlower : (G.room sign previous).good z.re -
        (G.room sign previous).collarWidth z.re < signedHeight sign z := by
      simpa only [G.entering_boundary sign j hpositive z.re hcommon] using hroom.2.1
    by_contra hupper
    have hheight : signedHeight sign z < (G.room sign previous).good z.re +
        (G.room sign previous).collarWidth z.re := lt_of_not_ge hupper
    have hordered := (G.room sign previous).ordered z.re hstart
    have hside := (G.room sign previous).side_positive z.re hstart
    have hprevroom : z ∈ (G.room sign previous).domain :=
      ⟨hstart, hordered.1.trans hlower, by linarith [hordered.2.1, hordered.2.2]⟩
    apply hcollar
    refine ⟨previous, hprevious.trans_le hj, hprevroom, ?_⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hstrict
    have htop : signedHeight sign z < (G.room sign j).good z.re +
        (G.room sign j).collarWidth z.re := by simpa only [if_pos hstrict] using hstop
    by_contra hbottom
    have hheight : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re <
        signedHeight sign z := lt_of_not_ge hbottom
    exact hcollar ⟨j, hstrict, hroom, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- The actual coupled domain contains a real point at every depth, and
its corrected cover clause is satisfied. This needs no coupled-packet
existence assumption, including at positive depth. -/
theorem coupled_cover_nonvacuity (G : AngularGeometry P) (sign : Bool) (p : Fin m) :
    (coupledDomain G sign p).Nonempty ∧
      ∀ z ∈ coupledDomain G sign p,
        (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior G sign j p) ∨
          ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar := by
  refine ⟨?_, coupled_domain_closed_cover G sign p⟩
  let root : Fin m := ⟨0, by have h := p.isLt; omega⟩
  let u := G.commonStart + 1
  have hstart : (G.room sign root).start < u := by rw [G.common_start]; dsimp [u]; linarith
  have hr := G.root_ray root rfl sign u hstart
  have hgood := (G.room sign root).collar_small u hstart
  have hwidth := (G.room sign root).collar_positive u hstart
  have hordered := (G.room sign root).ordered u hstart
  have hside := (G.room sign root).side_positive u hstart
  have hrootle : root ≤ p := by change 0 ≤ p.val; omega
  refine ⟨(u : ℂ), root, hrootle, hr, ?_⟩
  by_cases h : root < p
  · simp only [if_pos h, signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    linarith
  · have heq : root = p := le_antisymm hrootle (le_of_not_gt h)
    have hpositive : (0 : ℝ) < (G.room sign root).side u := by
      linarith [hordered.2.1, hgood.1]
    have hpSide : (0 : ℝ) < (G.room sign p).side u := by
      simpa only [heq] using hpositive
    simpa only [if_neg h, signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] using hpSide

#print axioms coupled_domain_closed_cover
#print axioms coupled_cover_nonvacuity

end Hilbert16.Blueprint

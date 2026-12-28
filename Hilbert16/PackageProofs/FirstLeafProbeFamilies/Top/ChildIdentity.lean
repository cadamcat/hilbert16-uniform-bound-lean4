import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TransitionIdentity
import Hilbert16.Retest.PrefixSupport
/-!
# Exact isolation at the original finite transition

The chosen child is either retained by the actual truncation or absent
from the original tree, in which case its actual value is zero. The
scaled finite transition then separates into earlier and later terms,
with the extracted current factor kept at its own background.
Source: 03-separation.tex:132–147,1065–1102.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Only the selected current factor is extracted; all child terms use
that same band's original determination. -/
def probeChildTransitionSum (E : PacketEvaluation C T)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m) (a : ℝ)
    (terms : Finset ℝ) (z : ℂ) : ℂ :=
  ∑ t ∈ terms, Complex.exp (((a - t : ℝ) : ℂ) *
    (T.geometry.determination sign p).scale p z) *
      (E.raw sign (PacketLabel.child p
        (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z

/-- The chosen child is retained or has zero actual value. This uses
absence in the original tree, rather than an equality of cutoffs. -/
theorem probe_child_retained_or_zero (E : PacketEvaluation C T)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m) (a : ℝ)
    (U : PrefixTruncation C.tree sign p (prefixCoefficients (exponentCoordinates m ν) p)
      (probeChildTransition (exponentCoordinates m ν) sign p a).budget)
    (z : ℂ) (hz : z ∈ E.domain sign
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a)) :
    a ∈ U.terms ∨
      (E.raw sign (PacketLabel.child p
        (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z = 0 := by
  classical
  by_cases hmem : a ∈ U.terms
  · exact Or.inl hmem
  · right
    have hbudget : a < (probeChildTransition (exponentCoordinates m ν) sign p a).budget := by
      dsimp only [probeChildTransition, childBudget]
      linarith [le_max_left a 0]
    have hmiss : a ∉ C.tree.children sign p (prefixCoefficients (exponentCoordinates m ν) p) :=
      fun hc => hmem ((U.exact_terms a).mpr ⟨hc, hbudget.trans U.deeper⟩)
    obtain ⟨r, hr⟩ := probe_sample_representative (E.raw sign (PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a)) hz
    rw [hr []]
    exact C.absent_raw sign p (prefixCoefficients (exponentCoordinates m ν) p) a
      hmiss r.representative (T.input z) r.contains

private theorem sum_split (terms : Finset ℝ) (a : ℝ) (f : ℝ → ℂ)
    (habsent : a ∉ terms → f a = 0) :
    (∑ t ∈ terms, f t) = (∑ t ∈ terms.filter (· < a), f t) + f a +
      ∑ t ∈ terms.filter (a < ·), f t := by
  classical
  have hsplit : ∀ t, f t = (if t < a then f t else 0) +
      (if t = a then f t else 0) + (if a < t then f t else 0) := by
    intro t
    rcases lt_trichotomy t a with h | rfl | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp
    · simp [h, h.ne', not_lt.mpr h.le]
  calc
    _ = ∑ t ∈ terms, ((if t < a then f t else 0) +
        (if t = a then f t else 0) + (if a < t then f t else 0)) :=
      Finset.sum_congr rfl fun t _ => hsplit t
    _ = _ := by
      by_cases ha : a ∈ terms
      · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ha, ite_true,
          ← Finset.sum_filter]
      · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ha, ite_false,
          habsent ha, ← Finset.sum_filter]

/-- The scaled parent equals its actual finite child sum plus its literal
scaled remainder, without any background change. -/
theorem probe_child_scaled_transition_identity (E : PacketEvaluation C T)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m) (a : ℝ)
    (terms : Finset ℝ) (U : Set ℂ)
    (V : FormulaEvaluation E (PacketFormula.transition sign p
      (prefixCoefficients (exponentCoordinates m ν) p) terms.toList) U)
    (z : ℂ) (hz : z ∈ U) (hroom : z ∈ (T.geometry.room sign p).domain) :
    Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z =
      probeChildTransitionSum E ν sign p a terms z +
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) * V.jet [] z := by
  rw [probe_transition_zeroth E sign p _ terms U V z hz hroom]
  simp only [PacketEvaluation.transitionRemainder, PacketEvaluation.rawValue]
  have hsum : probeChildTransitionSum E ν sign p a terms z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        ∑ t ∈ terms, Complex.exp (-(t : ℂ) * (T.geometry.determination sign p).scale p z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsum]
  ring

/-- The exact isolation defect is the scaled original remainder plus
all actual earlier and later terms. Zero insertion covers an absent child. -/
theorem probe_child_isolation_identity {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (ν : Hilbert16.Retest.FlagExponent m)
    (sign : Bool) (p : Fin m) (a : ℝ)
    (ht : probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (i : ι) (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign p).fringe)
    (hw : (A.test i).InWindow B.threshold z.re)
    (hchild : z ∈ (E i).domain sign
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a)) :
    let Tr := B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) ht
    Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
        ((E i).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
        ((E i).raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z =
      Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
        (Tr.evaluation i).jet [] z +
      probeChildTransitionSum (E i) ν sign p a (Tr.truncation.terms.filter (· < a)) z +
      probeChildTransitionSum (E i) ν sign p a (Tr.truncation.terms.filter (a < ·)) z := by
  classical
  let Tr := B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) ht
  have hid := probe_child_scaled_transition_identity (E i) ν sign p a
    Tr.truncation.terms _ (Tr.evaluation i) z ⟨hz, hw⟩ hz.1
  let f := fun t => Complex.exp (((a - t : ℝ) : ℂ) *
    ((A.test i).geometry.determination sign p).scale p z) *
      ((E i).raw sign (PacketLabel.child p
        (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z
  have hchosen : f a = ((E i).raw sign (PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z := by
    simp [f]
  have hsplit := sum_split Tr.truncation.terms a f (fun ha => by
    rcases probe_child_retained_or_zero (E i) ν sign p a Tr.truncation z hchild with h | h
    · exact (ha h).elim
    · exact hchosen.trans h)
  change probeChildTransitionSum (E i) ν sign p a Tr.truncation.terms z =
    probeChildTransitionSum (E i) ν sign p a (Tr.truncation.terms.filter (· < a)) z + f a +
      probeChildTransitionSum (E i) ν sign p a (Tr.truncation.terms.filter (a < ·)) z at hsplit
  rw [hsplit, hchosen] at hid
  dsimp only
  change _ = _
  linear_combination hid

end Hilbert16.PackageProofs.FirstLeafProbeFamilies

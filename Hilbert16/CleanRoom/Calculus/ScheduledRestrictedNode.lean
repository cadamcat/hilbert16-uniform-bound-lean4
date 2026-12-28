import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionMask
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.Retest.PrefixSupport
/-! # Restricting the two adjacent readings of one implicit step

Use the same finite prefix test on both sheets. A retained input has
its original jets and transitions. Otherwise both the parent and
every child read as zero. The equations and the derivative symbols
at zero are retained throughout.
Source: `04-calculus.tex:95–109,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)}
  {clean sign : Bool} {j : Fin m} {gain c : ℝ}

def OldItem.exponent : OldItem m q → FlagExponent m
  | .raw _ ν | .transition _ ν _ => ν

structure NodeSelection (j : Fin m) where
  keep : FlagExponent m → Prop
  base : keep 0
  cut_eq : ∀ ν, keep (cut j.val ν) ↔ keep ν

namespace NodeSelection

variable (U : NodeSelection j) (z : NodePoint symbols A sign j)

def restrict (U : NodeSelection j) (z : NodePoint symbols A sign j) : NodePoint symbols A sign j :=
  { z with here := z.here.restrictExponents U.keep, next := z.next.restrictExponents U.keep }

theorem nextCut (ν : FlagExponent m) : U.keep (cut (j.val + 1) ν) ↔ U.keep ν := by
  have eq : cut j.val (cut (j.val + 1) ν) = cut j.val ν := by
    refine coordinates_ext fun i => ?_
    by_cases h : i.val < j.val
    · simp only [cut_coordinates, ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
    · simp only [cut_coordinates, ite_eq_right h]
  exact (U.cut_eq _).symm.trans (eq.symm ▸ U.cut_eq ν)

theorem child (ν : FlagExponent m) (a : ℝ) : U.keep (ν + unit j a) ↔ U.keep ν := by
  rw [← U.cut_eq (ν + unit j a), cut_add, cut_unit_ge le_rfl, add_zero, U.cut_eq]

theorem exact_restrict (exact : z.Exact) : (U.restrict z).Exact := by
  refine ⟨exact.rate_value, ?_, ?_, ?_⟩
  · intro l
    simp only [restrict, Reading.restrict_base _ _ U.base]
    exact exact.rate_deriv l
  · intro r
    simp only [restrict, Reading.restrict_base _ _ U.base]
    exact exact.inner_equation r
  · intro r
    simp only [restrict, Reading.restrict_base _ _ U.base]
    exact exact.outer_equation r

open Classical in
theorem remainder (s : Source m q) (ν : FlagExponent m) (B : ℝ) :
    (U.restrict z).remainder clean s ν B =
      if U.keep ν then z.remainder clean s ν B else 0 := by
  classical
  by_cases on : U.keep ν
  · rw [ite_eq_left on]
    have parent := z.here.restrict_value s (prefixOf j.castSucc ν)
      (keep := U.keep) (by rw [ofPrefix_prefixOf]; exact (U.cut_eq ν).mpr on)
    have children (a : ℝ) := z.next.restrict_value s (prefixOf j.succ (ν + unit j a))
      (keep := U.keep) (by rw [ofPrefix_prefixOf]; exact (U.nextCut _).mpr ((U.child ν a).mpr on))
    funext x
    simp only [NodePoint.remainder, restrict, parent, children]
  · rw [ite_eq_right on]
    have parent := z.here.restrict_zero s (prefixOf j.castSucc ν)
      (keep := U.keep) (by rw [ofPrefix_prefixOf]; exact fun h => on ((U.cut_eq ν).mp h))
    have children (a : ℝ) := z.next.restrict_zero s (prefixOf j.succ (ν + unit j a))
      (keep := U.keep) (by rw [ofPrefix_prefixOf]; exact fun h => on ((U.child ν a).mp ((U.nextCut _).mp h)))
    funext x
    simp only [NodePoint.remainder, restrict, parent, children, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, sub_zero]

theorem smallZero {d : ℕ} (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) (B scale : ℝ) :
    Small 0 x w B scale := by
  refine ⟨contDiffAt_const, ?_⟩
  have zero : complexIndependentJet w (0 : ComplexSpace d → ℂ) = 0 := by
    induction w with
    | nil => rfl
    | cons slot rest ih =>
      funext y
      change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) y _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) y _ = 0
      rw [fderiv_const_apply]
      rfl
  rw [zero, Pi.zero_apply, norm_zero]
  exact (Real.exp_pos _).le

theorem meets (d : Demand m n k q)
    (read : (∀ o ∈ d.item, U.keep o.exponent) → z.Meets clean gain c d) :
    (U.restrict z).Meets clean gain c d := by
  classical
  cases d with
  | far | outer | step | rate => exact read (by simp [Demand.item])
  | regular =>
    have h := read (by simp [Demand.item])
    simp only [NodePoint.Meets, restrict, zeroJacobian_restrict _ _ _ _ U.base]
    exact h
  | raw s ν w M =>
    intro lt hs hν t ht
    by_cases on : U.keep ν
    · have h := read (by intro o ho; obtain rfl := Option.some.inj ho; exact on)
      rw [show (U.restrict z).next = z.next.restrictExponents U.keep from rfl, Reading.restrict_value _ _ _
        (keep := U.keep) (by rw [ofPrefix_prefixOf]; exact (U.nextCut ν).mpr on)]
      exact h lt hs hν t ht
    · rw [show (U.restrict z).next = z.next.restrictExponents U.keep from rfl,
        Reading.restrict_zero _ _ _ (by rw [ofPrefix_prefixOf]; exact fun h => on ((U.nextCut ν).mp h))]
      exact smallZero _ _ _ _
  | anti s ν r w M =>
    intro hs hν t ht
    by_cases on : U.keep ν
    · have h := read (by intro o ho; obtain rfl := Option.some.inj ho; exact on)
      rw [show (U.restrict z).next = z.next.restrictExponents U.keep from rfl,
        Reading.restrict_value _ _ _ (by rw [ofPrefix_prefixOf]; exact (U.nextCut ν).mpr on)]
      exact h hs hν t ht
    · rw [show (U.restrict z).next = z.next.restrictExponents U.keep from rfl,
        Reading.restrict_zero _ _ _ (by rw [ofPrefix_prefixOf]; exact fun h => on ((U.nextCut ν).mp h)),
        show wirtBar (unknownCoordinate n k r) (0 : ComplexSpace ((n + q) + k) → ℂ) = 0 from wirtBar_const _ 0]
      exact smallZero _ _ _ _
  | transition s ν B w M =>
    intro lt hs hν
    rw [U.remainder]
    split_ifs with on
    · exact read (by intro o ho; obtain rfl := Option.some.inj ho; exact on) lt hs hν
    · exact smallZero _ _ _ _

#print axioms exact_restrict
#print axioms remainder
#print axioms meets

end NodeSelection

end Hilbert16.CleanRoom.Series

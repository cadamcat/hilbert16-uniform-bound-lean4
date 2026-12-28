import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.CommonFlags
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.OrdinaryProducers.DifferentiatedCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary limit of one real derivative

The exponent-zero coefficient of an actual derivative packet is the germ of
one ordinary derivative of the original limit. On a common real room, the
derivative field's ordinary jets converge to the jets of that germ.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Insert an ordinary vector and leave the free coordinates at zero. -/
def ordinaryZeroIncl (n k : ℕ) : Space n →L[ℝ] Space (n + k) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => ContinuousLinearMap.proj i) (fun _ => 0))

theorem ordinaryZeroIncl_apply (n k : ℕ) (y : Space n) :
    ordinaryZeroIncl n k y = Fin.append y 0 := by
  ext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp [ordinaryZeroIncl, Fin.append_left]
  · simp [ordinaryZeroIncl, Fin.append_right]

theorem ordinaryZeroIncl_single (n k : ℕ) (i : Fin n) :
    ordinaryZeroIncl n k (Pi.single i (1 : ℝ)) = Pi.single (Fin.castAdd k i) 1 := by
  rw [ordinaryZeroIncl_apply]
  ext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · by_cases h : l = i
    · subst h
      simp [Fin.append_left]
    · have hne : Fin.castAdd k l ≠ Fin.castAdd k i :=
        fun heq => h (Fin.castAdd_inj.mp heq)
      simp [Fin.append_left, h, hne]
  · have hne : Fin.natAdd n l ≠ Fin.castAdd k i := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    simp [Fin.append_right, hne]

theorem append_split {n k : ℕ} (y : Space n) (z : Space k) :
    Fin.append y z = Fin.append y 0 + Fin.append 0 z := by
  ext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp

theorem fderiv_append_fixed {n k : ℕ} {f : Space (n + k) → ℝ}
    (z : Space k) (t : Space n) (i : Fin n)
    (hf : DifferentiableAt ℝ f (Fin.append t z)) :
    fderiv ℝ (fun y => f (Fin.append y z)) t (Pi.single i 1) =
      fderiv ℝ f (Fin.append t z) (Pi.single (Fin.castAdd k i) 1) := by
  let L := ordinaryZeroIncl n k
  have happend (y : Space n) : Fin.append y z = L y + Fin.append 0 z := by
    rw [show L y = Fin.append y 0 from ordinaryZeroIncl_apply n k y]
    exact append_split y z
  have hmap : HasFDerivAt (fun y : Space n => Fin.append y z) L t := by
    have heq : (fun y : Space n => Fin.append y z) = fun y => L y + Fin.append 0 z := by
      funext y
      exact happend y
    rw [heq]
    exact L.hasFDerivAt.add_const (Fin.append 0 z)
  have hcomp := hf.hasFDerivAt.comp t hmap
  have hfun : (fun y => f (Fin.append y z)) = f ∘ fun y => Fin.append y z := rfl
  rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, ordinaryZeroIncl_single]

theorem slice_ambientJet {n k : ℕ} (f : Space (n + k) → ℝ) (z : Space k)
    (t : Space n) (i : Fin n) (hf : DifferentiableAt ℝ f (Fin.append t z)) :
    ambientJet [Fin.castAdd k i] f (Fin.append t z) =
      ambientJet [i] (fun y => f (Fin.append y z)) t := by
  simp only [ambientJet]
  exact (fderiv_append_fixed z t i hf).symm

theorem ordinaryInput_append (P : RealPacketField Tag F n b) (t : Space n) (f : Space k) :
    P.ordinaryInput (Fin.append t f) = t := by
  funext j
  simp [RealPacketField.ordinaryInput, Fin.append_left]

theorem freeInput_append (P : RealPacketField Tag F n b) (t : Space n) (f : Space k) :
    P.freeInput (Fin.append t f) = f := by
  funext j
  simp [RealPacketField.freeInput, Fin.append_right]

theorem ordinaryJet_append (P : RealPacketField Tag F n b) (order : ℕ)
    (t : Space n) (f : Space k) :
    P.ordinaryJet order (Fin.append t f) =
      iteratedFDeriv ℝ order (fun s => P.value (Fin.append s f)) t := by
  simp only [RealPacketField.ordinaryJet, ordinaryInput_append, freeInput_append]

theorem ambientJet_singleton_sub {i : Fin n} {f g : Space n → ℝ} {x : Space n}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    ambientJet [i] (fun y => f y - g y) =ᶠ[𝓝 x]
      fun y => ambientJet [i] f y - ambientJet [i] g y := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hyf hyg
  simp only [ambientJet]
  have hsub : (fun y => f y - g y) = f - g := by
    funext y
    rfl
  rw [hsub, fderiv_sub hyf.differentiableAt hyg.differentiableAt, sub_apply]

/-- Casting a representative along an equality of lifted functions preserves
its value. -/
theorem representativeAt_value_of_eq {s : ℕ} {g g' : LiftedFunction Tag s}
    {l : Tag} {x : ComplexSpace s} (eqn : g = g') (r : RepresentativeAt g l x) :
    (eqn ▸ r : RepresentativeAt g' l x).value = r.value := by
  cases eqn
  rfl

/-- One real ordinary derivative, realized on the derivative packet's core
and on the same real room, has the ambient jet of the original limit as an
ordinary packet limit. Positivity is the frozen packet hypothesis. The same
real room is the cofinal restriction of the prepared field.
Source: 04-calculus.tex:387–400; 05-elimination.tex:710–724. -/
theorem differentiated_ordinary_limit
    (P : RealPacketField Tag F n b) (limit : OrdinaryPacketLimit P)
    (positive : P.Positive) (S : OwningDerivativeSymbols P.core) (i : Fin n)
    (I : IndependentDerivativePacket P.core S (Fin.castAdd k i, false))
    (Q : RealPacketField Tag F n b)
    (hcore : Q.core = I.core)
    (hflag : SamePacketFlag P Q)
    (hroom : P.core.realDomain ⊆ Q.core.realDomain)
    (hvalue : ∀ x ∈ P.core.realDomain,
      Q.value x = ambientJet [Fin.castAdd k i] P.value x) :
    ∃ L : OrdinaryPacketLimit Q, L.value = ambientJet [i] limit.value := by
  have hcommon : SamePacketFlag Q P := hflag.reverse_on_common_room hroom
  refine ⟨{
    value := ambientJet [i] limit.value
    analytic_at := analyticAt_ambientJet limit.analytic_at [i]
    room := limit.room
    room_positive := limit.room_positive
    analytic := fun x hx => analyticAt_ambientJet (limit.analytic x hx) [i]
    room_inside := fun y hy => hcommon.ordinary_subset (limit.room_inside hy)
    zero_coefficient := by
      intro sign
      rw [hcore]
      exact differentiated_limit_zero_coefficient P limit positive S i I sign
    convergence := by
      intro derivativeOrder R
      obtain ⟨R', hrefines, hball, hconverges⟩ :=
        limit.convergence (derivativeOrder + 1) R
      refine ⟨R', hrefines, hball, ?_⟩
      intro T
      have hfirst : P.core.firstBand = Q.core.firstBand := by
        apply Fin.ext
        rw [P.core.firstBand_zero, Q.core.firstBand_zero]
      have hTfirst : T.firstBand = Q.core.firstBand := by
        apply Fin.ext
        rw [T.firstBand_zero, Q.core.firstBand_zero]
      have hlog : P.core.logarithm = Q.core.logarithm := hflag.logarithm.symm
      have hbackground : P.core.background = Q.core.background := hflag.background.symm
      have hlogAt (j : Fin m) :
          Q.core.logarithm true T.firstBand j =
            P.core.logarithm true P.core.firstBand j := by
        rw [hTfirst, ← hfirst, ← hlog]
      have hbackgroundAt (j : Fin m) :
          Q.core.background true T.firstBand j =
            P.core.background true P.core.firstBand j := by
        rw [hTfirst, ← hfirst, ← hbackground]
      have hTP_lift (q : ℕ) : T.lift q = P.core.realLift (T.point q) := by
        calc
          T.lift q = Q.core.realLift (T.point q) := T.lift_real q
          _ = P.core.realLift (T.point q) :=
            hflag.lift (T.point q) (T.point_admissible q)
      let TP : PacketTargets P.core R' := {
        firstBand := P.core.firstBand
        firstBand_zero := P.core.firstBand_zero
        point := T.point
        point_admissible := fun q => hflag.domain_subset (T.point_admissible q)
        lift := T.lift
        lift_real := hTP_lift
        central := fun q => by
          let r := P.core.realCentral (T.point q)
            (hflag.domain_subset (T.point_admissible q))
          exact {
            representative := r.representative
            contains := r.contains
            same_lift := r.same_lift.trans (hTP_lift q).symm
          }
        logarithm := fun q j => hlogAt j ▸ T.logarithm q j
        background := fun q j => hbackgroundAt j ▸ T.background q j
        logarithm_real := fun q j => by
          rw [representativeAt_value_of_eq (hlogAt j) (T.logarithm q j)]
          exact T.logarithm_real q j
        background_real := fun q j => by
          rw [representativeAt_value_of_eq (hbackgroundAt j) (T.background q j)]
          exact T.background_real q j
        ordinary_range := T.ordinary_range
        flag := T.flag
        flag_saturated := T.flag_saturated
        flag_scale := fun q j => by
          rw [representativeAt_value_of_eq (hlogAt j) (T.logarithm q j)]
          exact T.flag_scale q j
        flag_background := fun q j => by
          rw [representativeAt_value_of_eq (hbackgroundAt j) (T.background q j)]
          exact T.flag_background q j
      }
      have hconverges' := hconverges TP
      let x (q : ℕ) := T.point q
      let a (q : ℕ) := Q.ordinaryInput (x q)
      let z (q : ℕ) := Q.freeInput (x q)
      let slice (q : ℕ) : Space n → ℝ := fun t => P.value (Fin.append t (z q))
      let sliceDiff (q : ℕ) : Space n → ℝ := fun t => slice q t - limit.value t
      let jet : Space n → ℝ := ambientJet [i] limit.value
      have hsplit (q : ℕ) : Fin.append (a q) (z q) = x q := by
        change Fin.append (Q.ordinaryInput (x q)) (Q.freeInput (x q)) = x q
        unfold RealPacketField.ordinaryInput RealPacketField.freeInput
        exact Fin.append_castAdd_natAdd (f := x q)
      have hxP (q : ℕ) : x q ∈ P.core.realDomain :=
        hflag.domain_subset (T.point_admissible q)
      have hprod (q : ℕ) := (P.core.real_domain_product (x q)).mp (hxP q)
      have haP (q : ℕ) : a q = P.ordinaryInput (x q) := rfl
      have hsliceDomain (q : ℕ) (t : Space n) (ht : t ∈ P.core.ordinaryDomain) :
          Fin.append t (z q) ∈ P.core.realDomain := by
        apply (P.core.real_domain_product (Fin.append t (z q))).2
        constructor
        · simpa [ordinaryInput_append] using ht
        · simpa [freeInput_append, z, RealPacketField.freeInput] using (hprod q).2
      have hlocal (q : ℕ) :
          (fun t => Q.value (Fin.append t (z q))) =ᶠ[𝓝 (a q)]
            fun t => ambientJet [i] (slice q) t := by
        have ha : a q ∈ P.core.ordinaryDomain := by
          rw [haP q]
          exact (hprod q).1
        filter_upwards [P.core.ordinaryDomain_open.mem_nhds ha] with t ht
        rw [hvalue (Fin.append t (z q)) (hsliceDomain q t ht)]
        exact slice_ambientJet P.value (z q) t i
          (P.analytic (Fin.append t (z q)) (hsliceDomain q t ht)).differentiableAt
      have hDjet (q : ℕ) :
          Q.ordinaryJet derivativeOrder (x q) =
            iteratedFDeriv ℝ derivativeOrder (fun t => ambientJet [i] (slice q) t) (a q) := by
        rw [← hsplit q, ordinaryJet_append Q derivativeOrder (a q) (z q)]
        exact ((hlocal q).iteratedFDeriv ℝ derivativeOrder).self_of_nhds
      have hsliceAnalytic (q : ℕ) : AnalyticAt ℝ (slice q) (a q) := by
        let L := ordinaryZeroIncl n k
        have hmap : AnalyticAt ℝ (fun t : Space n => Fin.append t (z q)) (a q) := by
          have heq : (fun t : Space n => Fin.append t (z q)) =
              fun t => L t + Fin.append 0 (z q) := by
            funext t
            rw [show L t = Fin.append t 0 from ordinaryZeroIncl_apply n k t]
            exact append_split t (z q)
          rw [heq]
          exact (L.analyticAt (a q)).add analyticAt_const
        have hf : AnalyticAt ℝ P.value (Fin.append (a q) (z q)) := by
          rw [hsplit q]
          exact P.analytic (x q) (hxP q)
        change AnalyticAt ℝ (P.value ∘ fun t => Fin.append t (z q)) (a q)
        exact AnalyticAt.comp hf hmap
      have hlimitAnalytic (q : ℕ) : AnalyticAt ℝ limit.value (a q) := by
        apply limit.analytic
        have hb := hball (P.ordinaryInput (x q)) (T.ordinary_range q)
        rw [haP q]
        exact hb
      have hsourcePoint (q : ℕ) :
          iteratedFDeriv ℝ (derivativeOrder + 1) (sliceDiff q) (a q) =
            P.ordinaryJet (derivativeOrder + 1) (x q) -
              iteratedFDeriv ℝ (derivativeOrder + 1) limit.value
                (P.ordinaryInput (x q)) := by
        have hsub := iteratedFDeriv_sub_apply (i := derivativeOrder + 1)
          ((hsliceAnalytic q).contDiffAt (n := (derivativeOrder + 1 : ℕ)))
          ((hlimitAnalytic q).contDiffAt (n := (derivativeOrder + 1 : ℕ)))
        have hpjet : P.ordinaryJet (derivativeOrder + 1) (x q) =
            iteratedFDeriv ℝ (derivativeOrder + 1) (slice q) (a q) := by
          rw [← hsplit q]
          exact ordinaryJet_append P (derivativeOrder + 1) (a q) (z q)
        calc
          _ = iteratedFDeriv ℝ (derivativeOrder + 1) (slice q) (a q) -
              iteratedFDeriv ℝ (derivativeOrder + 1) limit.value (a q) := hsub
          _ = _ := by rw [← hpjet, haP q]
      have hsource : Tendsto
          (fun q => iteratedFDeriv ℝ (derivativeOrder + 1) (sliceDiff q) (a q))
          atTop (𝓝 0) := by
        have hsourceEq :
            (fun q => iteratedFDeriv ℝ (derivativeOrder + 1) (sliceDiff q) (a q)) =
              fun q => P.ordinaryJet (derivativeOrder + 1) (x q) -
                iteratedFDeriv ℝ (derivativeOrder + 1) limit.value
                  (P.ordinaryInput (x q)) := by
          funext q
          exact hsourcePoint q
        rw [hsourceEq]
        exact hconverges'
      have hsourceNorm : Tendsto
          (fun q => ‖iteratedFDeriv ℝ (derivativeOrder + 1) (sliceDiff q) (a q)‖)
          atTop (𝓝 (0 : ℝ)) := by
        simpa using hsource.norm
      have hbound (q : ℕ) :
          ‖Q.ordinaryJet derivativeOrder (x q) -
              iteratedFDeriv ℝ derivativeOrder jet (a q)‖ ≤
            ‖iteratedFDeriv ℝ (derivativeOrder + 1) (sliceDiff q) (a q)‖ := by
        have hjetDiff :=
          ambientJet_singleton_sub (i := i) (hsliceAnalytic q) (hlimitAnalytic q)
        have hjetDeriv := ((hjetDiff.iteratedFDeriv ℝ derivativeOrder).self_of_nhds)
        have hsubJet := iteratedFDeriv_sub_apply (i := derivativeOrder)
          ((analyticAt_ambientJet (hsliceAnalytic q) [i]).contDiffAt
            (n := (derivativeOrder : ℕ)))
          ((analyticAt_ambientJet (hlimitAnalytic q) [i]).contDiffAt
            (n := (derivativeOrder : ℕ)))
        have htargetEq :
            Q.ordinaryJet derivativeOrder (x q) -
                iteratedFDeriv ℝ derivativeOrder jet (a q) =
              iteratedFDeriv ℝ derivativeOrder (ambientJet [i] (sliceDiff q)) (a q) := by
          calc
            _ = iteratedFDeriv ℝ derivativeOrder (fun t => ambientJet [i] (slice q) t) (a q) -
                iteratedFDeriv ℝ derivativeOrder jet (a q) := by rw [hDjet q]
            _ = iteratedFDeriv ℝ derivativeOrder
                  (fun t => ambientJet [i] (slice q) t - jet t) (a q) := hsubJet.symm
            _ = _ := hjetDeriv.symm
        rw [htargetEq]
        have hsliceFun : sliceDiff q = slice q - limit.value := rfl
        rw [hsliceFun]
        have hnorm := norm_iteratedFDeriv_ambientJet_le
          ((hsliceAnalytic q).sub (hlimitAnalytic q)) [i] derivativeOrder
        simpa [List.length_singleton] using hnorm
      have hnorm := squeeze_zero
        (fun q => norm_nonneg
          (Q.ordinaryJet derivativeOrder (x q) -
            iteratedFDeriv ℝ derivativeOrder jet (a q)))
        hbound hsourceNorm
      exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  }, rfl⟩

#print axioms ordinaryZeroIncl_apply
#print axioms ordinaryZeroIncl_single
#print axioms fderiv_append_fixed
#print axioms slice_ambientJet
#print axioms ordinaryJet_append
#print axioms ambientJet_singleton_sub
#print axioms differentiated_ordinary_limit

end Hilbert16.OrdinaryProducers

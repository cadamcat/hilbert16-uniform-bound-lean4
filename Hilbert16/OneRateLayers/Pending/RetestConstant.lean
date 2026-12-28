import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorGerm
/-!
# Constants under the retest transport
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem coordinateDerivative_chartConstant {Context : Type*}
    (c : Retest.OrdinaryChart Context) (i : Fin c.dimension) (z : ℂ) :
    ComplexChartGerm.coordinateDerivative i (chartConstant c z) = 0 := by
  apply ComplexChartGerm.ext
  apply Subtype.ext
  change (ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
    (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const)).val = 0
  rw [ComplexOrdinaryGerm.directionalDerivative_ofFun]
  have h : (fun w : Fin c.dimension → ℝ => fderiv ℝ (fun _ : Fin c.dimension → ℝ => z) w (Pi.single i 1)) = 0 := by
    ext w
    rw [fderiv_const_apply]
    rfl
  rw [h]
  rfl

private theorem iteratedJet_chartConstant_of_ne_nil {Context : Type*}
    (c : Retest.OrdinaryChart Context) (z : ℂ) :
    ∀ (word : List (Fin c.dimension)), word ≠ [] →
      ComplexChartGerm.iteratedJet word (chartConstant c z) = 0
  | [], h => False.elim (h rfl)
  | i :: rest, _ => by
    by_cases hrest : rest = []
    · subst rest
      change ComplexChartGerm.coordinateDerivative i (chartConstant c z) = 0
      exact coordinateDerivative_chartConstant c i z
    · change ComplexChartGerm.coordinateDerivative i
        (ComplexChartGerm.iteratedJet rest (chartConstant c z)) = 0
      rw [iteratedJet_chartConstant_of_ne_nil c z rest hrest]
      exact ComplexChartGerm.coordinateDerivative_zero i

private theorem pullback_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} (φ : Retest.OrdinaryChartMap c d) (z : ℂ) :
    ComplexChartMap.pullback φ (chartConstant d z) = chartConstant c z := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point
    (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const
  rw [ComplexOrdinaryGerm.pullback_ofFun]
  rfl

private theorem weightedJet_apply {Context : Type*}
    {c d : Retest.OrdinaryChart Context}
    (φ : Retest.OrdinaryChartMap c d) (word : List (Fin d.dimension))
    (weight : ComplexChartGerm c) (f : ComplexChartGerm d) :
    ComplexChartMap.weightedJet φ word weight f =
      weight * ComplexChartMap.pullback φ (ComplexChartGerm.iteratedJet word f) := rfl

private theorem coordinateTaylorJet_chartConstant_of_ne_nil {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (hw : word ≠ []) (z : ℂ) :
    coordinateTaylorJet φ inc word (chartConstant d z) = 0 := by
  unfold coordinateTaylorJet
  simp only [AddMonoidHom.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro slots _
  rw [weightedJet_apply]
  have hne : List.ofFn slots ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_ofFn] at hlen
    cases word with
    | nil => exact hw rfl
    | cons x xs => exact Nat.succ_ne_zero _ hlen
  rw [iteratedJet_chartConstant_of_ne_nil d z (List.ofFn slots) hne]
  simp

private theorem coordinateTaylorJet_chartConstant_nil {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) (z : ℂ) :
    coordinateTaylorJet φ inc [] (chartConstant d z) = chartConstant c z := by
  unfold coordinateTaylorJet
  simp only [AddMonoidHom.finsetSum_apply]
  have huniq : Unique (Fin ([] : List (Retest.FlagExponent m)).length → Fin d.dimension) := by
    dsimp; infer_instance
  rw [Fintype.sum_unique, weightedJet_apply]
  dsimp only [List.length, Nat.factorial]
  rw [Fin.prod_univ_zero]
  have h_ofFn : List.ofFn (default : Fin 0 → Fin d.dimension) = [] := rfl
  rw [h_ofFn]
  have h_pullback := pullback_chartConstant φ z
  have h_iter : ComplexChartGerm.iteratedJet [] (chartConstant d z) = chartConstant d z := rfl
  rw [h_iter, h_pullback]
  simp only [Nat.cast_one, inv_one, mul_one]
  have h_one : chartConstant c 1 = 1 := by
    apply ComplexChartGerm.ext
    rfl
  rw [h_one, one_mul]

private theorem extendCoefficients_constant {m m' : ℕ} {Context : Type*}
    (d : Retest.OrdinaryChart Context)
    (e : Retest.FlagInsertion m m') (z : ℂ) (μ : Retest.FlagExponent m') :
    e.extendCoefficients (fun ν => if ν = 0 then chartConstant d z else 0) μ =
      if μ = 0 then chartConstant d z else 0 := by
  change Function.extend e.map (fun ν => if ν = 0 then chartConstant d z else 0) 0 μ = _
  have hinj : Function.Injective e.map := e.orderEmbedding.injective
  by_cases hμ : μ = 0
  · subst μ
    have h0 : (0 : Retest.FlagExponent m') = e.map 0 := (map_zero e.addMonoidHom).symm
    rw [h0, hinj.extend_apply]
    simp
  · rw [if_neg hμ]
    by_cases hrange : ∃ ν, e.map ν = μ
    · obtain ⟨ν, rfl⟩ := hrange
      rw [hinj.extend_apply]
      have hν : ν ≠ 0 := by
        rintro rfl
        exact hμ (map_zero e.addMonoidHom)
      simp [hν]
    · exact Function.extend_apply' _ _ _ hrange

private theorem chartConstant_zero_of_zero {Context : Type*}
    {c d : Retest.OrdinaryChart Context} (φ : Retest.OrdinaryChartMap c d) (z : ℂ)
    (h : chartConstant d z = 0) : chartConstant c z = 0 := by
  have h_pb := pullback_chartConstant φ z
  rw [← h_pb, h, map_zero]

private theorem extractTaylorCoefficient_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    {A B : Set (Retest.FlagExponent m)}
    (hA : Retest.PrefixLeftFinite A) (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (z : ℂ)
    (hA_supp : chartConstant d z ≠ 0 → (0 : Retest.FlagExponent m) ∈ A)
    (g : Retest.FlagExponent m) :
    Retest.extractTaylorCoefficient hA hB hpos
      (fun p => coordinateTaylorJet φ inc p.2 (if p.1 = 0 then chartConstant d z else 0)) g =
      if g = 0 then chartConstant c z else 0 := by
  by_cases hz : chartConstant d z = 0
  · have hcz : chartConstant c z = 0 := chartConstant_zero_of_zero φ z hz
    have hzero : (fun p : Retest.FlagExponent m × List (Retest.FlagExponent m) =>
        coordinateTaylorJet φ inc p.2 (if p.1 = 0 then chartConstant d z else 0)) = 0 := by
      ext p
      rw [Pi.zero_apply]
      by_cases hp1 : p.1 = 0
      · rw [if_pos hp1, hz, map_zero]
      · rw [if_neg hp1, map_zero]
    rw [hzero]
    unfold Retest.extractTaylorCoefficient
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    by_cases hg : g = 0
    · rw [if_pos hg, hcz]
    · rw [if_neg hg]
  · have h0 : (0 : Retest.FlagExponent m) ∈ A := hA_supp hz
    unfold Retest.extractTaylorCoefficient
    by_cases hg : g = 0
    · subst g
      rw [if_pos rfl]
      have hmem : ((0 : Retest.FlagExponent m), ([] : List (Retest.FlagExponent m))) ∈
          (Retest.finite_taylorCoefficientFiber hA hB hpos 0).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨h0, fun b hb => (List.not_mem_nil hb).elim, add_zero 0⟩
      have hsum : ∑ p ∈ (Retest.finite_taylorCoefficientFiber hA hB hpos 0).toFinset,
          coordinateTaylorJet φ inc p.2 (if p.1 = 0 then chartConstant d z else 0) =
          coordinateTaylorJet φ inc [] (if (0 : Retest.FlagExponent m) = 0 then chartConstant d z else 0) := by
        apply Finset.sum_eq_single ((0 : Retest.FlagExponent m), ([] : List (Retest.FlagExponent m)))
        · intro p hp hpne
          rcases p with ⟨p1, p2⟩
          simp only [Set.Finite.mem_toFinset, Retest.taylorCoefficientFiber, Set.mem_setOf_eq] at hp
          by_cases hp1 : p1 = 0
          · subst hp1
            have hsum0 : p2.sum = 0 := by
              simpa only [zero_add] using hp.2.2
            have hwords : p2 ∈ Retest.coefficientWords B 0 := ⟨hp.2.1, hsum0⟩
            rw [Retest.coefficientWords_zero hpos] at hwords
            have hp2 : p2 = [] := Set.mem_singleton_iff.mp hwords
            subst p2
            exact (hpne rfl).elim
          · rw [if_neg hp1, map_zero]
        · intro hnot
          exact (hnot hmem).elim
      rw [hsum, if_pos rfl]
      exact coordinateTaylorJet_chartConstant_nil φ inc z
    · rw [if_neg hg]
      apply Finset.sum_eq_zero
      rintro ⟨p1, p2⟩ hp
      simp only [Set.Finite.mem_toFinset, Retest.taylorCoefficientFiber, Set.mem_setOf_eq] at hp
      by_cases hp1 : p1 = 0
      · subst hp1
        simp only [if_true]
        have hne : p2 ≠ [] := by
          rintro rfl
          have : g = 0 := by simpa using hp.2.2.symm
          exact hg this
        exact coordinateTaylorJet_chartConstant_of_ne_nil φ inc p2 hne z
      · simp only [if_neg hp1, map_zero]

/-- The retest transport fixes constant arrays. -/
theorem retestTransport_constant (R : RetestCoordinates D D') (sign : Bool) (z : ℂ) :
    retestTransport R sign (flagConstant m (b := b) (fun _ => z)) = flagConstant m' (fun _ => z) := by
  let c : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let a : FlagArray m n b := flagConstant m (b := b) (fun _ => z)
  have ha_coeff : ∀ ν, a.coeff ν = if ν = 0 then ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const else 0 := by
    intro ν
    change (CoefficientArray.constantHom m _ (ordinaryGermAt b (fun _ => z))).coeff ν = _
    rw [CoefficientArray.coeff_constantHom]
    unfold ordinaryGermAt
    rw [dif_pos analyticAt_const]
  let paired : PairedArray m n b := fun _ => a
  let src : PairedChartArray m d := pairedArrayInChart () paired
  have hsrc : ∀ s ν, (src s).coeff ν = if ν = 0 then chartConstant d z else 0 := by
    intro s ν
    dsimp [src, pairedArrayInChart, paired]
    rw [ha_coeff ν]
    by_cases hν : ν = 0
    · rw [if_pos hν, if_pos hν]
      rfl
    · rw [if_neg hν, if_neg hν]
      rfl
  let T := retestTaylor R paired
  have h_ext : ∀ μ, T.insertion.extendCoefficients ((src sign).coeff) μ = if μ = 0 then chartConstant d z else 0 := by
    intro μ
    have h_eq : (src sign).coeff = fun ν => if ν = 0 then chartConstant d z else 0 := by
      funext ν
      exact hsrc sign ν
    rw [h_eq]
    exact extendCoefficients_constant d T.insertion z μ
  have hA_supp : chartConstant d z ≠ 0 → (0 : Retest.FlagExponent m') ∈ T.rawSupport sign := by
    intro hz
    apply T.retained_support sign
    rw [Retest.FlagInsertion.coeff_seriesRingHom]
    intro h0
    change T.insertion.extendCoefficients ((src sign).coeff) 0 = 0 at h0
    rw [h_ext 0] at h0
    simp only [if_true] at h0
    exact hz h0
  have hT_apply : ∀ ν, T.apply sign ν = if ν = 0 then chartConstant c z else 0 := by
    intro ν
    rw [TaylorRetest.apply_eq_operator]
    unfold TaylorRetest.operator
    dsimp [T]
    change Retest.coefficientTransport (T.raw_left_finite sign) (T.increment_left_finite sign)
      (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (T.insertion.extendCoefficients ((src sign).coeff)) ν = _
    have h_ext_eq : T.insertion.extendCoefficients ((src sign).coeff) =
        (fun μ => if μ = 0 then chartConstant d z else 0) := funext h_ext
    rw [h_ext_eq]
    unfold Retest.coefficientTransport
    dsimp
    exact extractTaylorCoefficient_chartConstant (T.raw_left_finite sign) (T.increment_left_finite sign)
      (T.increment_positive sign) T.ordinary (T.increment sign) z hA_supp ν
  have h_germ : ∀ ν, (T.apply sign ν).germ = (flagConstant m' (b := b') (fun _ => z)).coeff ν := by
    intro ν
    rw [hT_apply ν]
    have h_flag : (flagConstant m' (b := b') (fun _ => z)).coeff ν =
        if ν = 0 then ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const else 0 := by
      change (CoefficientArray.constantHom m' _ (ordinaryGermAt b' (fun _ => z))).coeff ν = _
      rw [CoefficientArray.coeff_constantHom]
      unfold ordinaryGermAt
      rw [dif_pos analyticAt_const]
    rw [h_flag]
    by_cases hν : ν = 0
    · rw [if_pos hν, if_pos hν]
      rfl
    · rw [if_neg hν, if_neg hν]
      rfl
  unfold retestTransport
  change arrayOfCoeff (fun ν => (T.apply sign ν).germ) = flagConstant m' (fun _ => z)
  have h_fun : (fun ν => (T.apply sign ν).germ) = (flagConstant m' (fun _ => z)).coeff := by
    funext ν
    exact h_germ ν
  rw [h_fun]
  unfold arrayOfCoeff
  rw [dif_pos (flagConstant m' (fun _ => z)).prefixLeftFinite]

end Hilbert16.OneRateLayers

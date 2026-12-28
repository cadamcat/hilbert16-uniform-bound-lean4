import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalPositive
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Tools.RetestFormalZeroUniqueness
import Hilbert16.CleanRoom.Tools.RetestSharedRealLeading
import Hilbert16.CleanRoom.Tools.RetestSharedRealTargets
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The leading normalization read from the actual prepared field -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.CleanRoom.PacketFormula
open Hilbert16.EliminationNormalization (exponentCoordinates_zero_eq)
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

private theorem target_actual_real {R : PacketRequest m n k b} (T : PacketTargets Q R) (a : ℕ) :
    T.actualValue a = Q.realFunction (T.point a) := by
  unfold PacketTargets.actualValue
  rw [RepresentativeAt.value_eq_of_eq (T.central a) (Q.realCentral _ (T.point_admissible a))
    (T.lift_real a) rfl, Q.realFunction_identity]

private theorem germ_from_coefficient_values (X : PacketCore Tag F n b) (ν : FlagExponent m) :
    ((fun t : Space n => (X.coefficient true (exponentCoordinates m ν)).value
      (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = ((X.tree.array true).coeff ν).val := by
  rw [(X.coefficient true (exponentCoordinates m ν)).coefficient_germ, exponentOfCoordinates_coordinates]

/-- Multiplication by a literal scale monomial shifts the first paired
exponent on the common real room and preserves its ordinary leading
germ. The real target comparison identifies
these coefficients directly from the two selected data.
Source: `03-separation.tex:228–253,1181–1218`; `04-calculus.tex:561–586`; `05-elimination.tex:687–705`. -/
theorem leading_shift_of_scaled_room (D : PacketData C) (E : PacketData Q)
    (room : Q.realDomain ⊆ C.realDomain)
    (scale : ∀ x ∈ Q.realDomain, C.realScaleFunction x = Q.realScaleFunction x)
    (background : ∀ x ∈ Q.realDomain, C.realBackgroundFunction x = Q.realBackgroundFunction x)
    (ν shift : FlagExponent m) (first : FirstPairedExponent C ν)
    (normalized : ∀ x ∈ Q.realDomain, Q.realFunction x =
      (Real.exp (∑ j, exponentCoordinates m shift j * Q.realScaleFunction x j) : ℂ) * C.realFunction x) :
    FirstPairedExponent Q (ν-shift) ∧
      ∀ sign, (Q.tree.array sign).coeff (ν-shift) = (C.tree.array sign).coeff ν := by
  have nz : ¬ C.tree.array.IsZero := fun h => by
    obtain ⟨sg, coeff⟩ := first.1
    exact coeff (h sg ν)
  obtain ⟨η, present, below, paired, limits⟩ := realLeadingSeparation D nz
  have exactExponent : η = ν := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨sg, coeff⟩ := present
      exact coeff (first.2 sg _ lt)
    · obtain ⟨sg, coeff⟩ := first.1
      exact coeff (below sg _ lt)
  subst η
  have oldNonzero : (C.tree.array true).coeff ν ≠ 0 := by
    obtain ⟨sg, h⟩ := present
    cases sg
    · rwa [paired]
    · exact h
  let r := (PacketRequest.nonempty m n k b).some
  obtain ⟨r₀, _, _, oldLimit⟩ := limits r
  let old (t : Space n) := (C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ))
  have oldVanishing {U : Set (Space n)} (hU : IsOpen U) (base : b ∈ U)
      (pointwise : ∀ t ∈ U, old t = 0) : False := by
    apply oldNonzero
    apply Subtype.ext
    rw [← germ_from_coefficient_values C ν]
    apply Germ.coe_eq.mpr
    filter_upwards [hU.mem_nhds base] with t ht
    exact pointwise t ht
  have oldRead {R : PacketRequest m n k b} (refines : r₀.Refines R) (T : PacketTargets Q R)
      (t : Space n) (ordinary : ∀ a j, T.point a (Fin.castAdd k j) = t j) :
      Tendsto (T.normalizedValue (ν-shift)) atTop (𝓝 (old t)) := by
    let S := (T.transferReal (fun a => room (T.point_admissible a))
      (fun a => scale _ (T.point_admissible a)) (fun a => background _ (T.point_admissible a))).weaken refines
    have read := PacketTargets.normalizedValue_limit_constant S ν t ordinary (oldLimit S)
    refine read.congr fun a => ?_
    rw [PacketTargets.normalizedValue_real, PacketTargets.normalizedValue_real]
    rw [normalized _ (T.point_admissible a), Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    have coords (j : Fin m) : exponentCoordinates m ν j =
        exponentCoordinates m (ν-shift) j + exponentCoordinates m shift j := by
      have h := congrArg (fun x => exponentCoordinates m x j) (sub_add_cancel ν shift).symm
      rwa [Hilbert16.EliminationNormalization.exponentCoordinates_add, Pi.add_apply] at h
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have sameScale : S.flag.scale a j = Q.realScaleFunction (T.point a) j := by
      change T.flag.scale a j = Q.realScaleFunction (T.point a) j
      rw [T.flag_scale_real]
    rw [coords j, Complex.ofReal_add, add_mul, sameScale] <;> simp only [T.flag_scale_real]
  have Qnz : ¬ Q.tree.array.IsZero := by
    intro zero
    obtain ⟨R, refines, zeroAt⟩ := realZeroSeparation E zero r₀
    obtain ⟨U, hU, base, targets⟩ := Hilbert16.CleanRoom.PacketData.constantOrdinaryTargets E R
    apply oldVanishing hU base
    intro t ht
    obtain ⟨T, ordinary⟩ := targets t ht
    apply tendsto_nhds_unique (oldRead refines T t ordinary)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [zeroAt T] with a ha
    simp only [PacketTargets.normalizedValue, ha, mul_zero]
  obtain ⟨μ, firstQ, belowQ, pairQ, limitQ⟩ := realLeadingSeparation E Qnz
  obtain ⟨R, refines, _, convergence⟩ := limitQ r₀
  obtain ⟨U, hU, base, targets⟩ := Hilbert16.CleanRoom.PacketData.constantOrdinaryTargets E R
  let result (t : Space n) := (Q.coefficient true (exponentCoordinates m μ)).value (fun j => (t j : ℂ))
  have qNonzero : (Q.tree.array true).coeff μ ≠ 0 := by
    obtain ⟨sg, h⟩ := firstQ
    cases sg
    · rwa [pairQ]
    · exact h
  have qVanishing (pointwise : ∀ t ∈ U, result t = 0) : False := by
    apply qNonzero
    apply Subtype.ext
    rw [← germ_from_coefficient_values Q μ]
    apply Germ.coe_eq.mpr
    filter_upwards [hU.mem_nhds base] with t ht
    exact pointwise t ht
  have decay (T : PacketTargets Q R) (a b : FlagExponent m) {u v : ℂ}
      (lt : a < b) (uLimit : Tendsto (T.normalizedValue a) atTop (𝓝 u))
      (vLimit : Tendsto (T.normalizedValue b) atTop (𝓝 v)) : u = 0 := by
    have limit := Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero T.flag (b-a) (sub_pos.mpr lt)
    have cast : Tendsto (fun q => (Real.exp (-(∑ j, exponentCoordinates m (b-a) j * T.flag.scale q j)) : ℂ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp limit
    have vanish := (cast.mul vLimit).congr
      (fun q => (Hilbert16.CleanRoom.PacketTargets.normalizedValue_ratio T a b q).symm)
    exact tendsto_nhds_unique uLimit (by simpa only [zero_mul] using vanish)
  have μshift : μ = ν-shift := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · apply qVanishing
      intro t ht
      obtain ⟨T, ordinary⟩ := targets t ht
      exact decay T μ (ν-shift) lt (PacketTargets.normalizedValue_limit_constant T μ t ordinary (convergence T))
        (oldRead refines T t ordinary)
    · apply oldVanishing hU base
      intro t ht
      obtain ⟨T, ordinary⟩ := targets t ht
      exact decay T (ν-shift) μ lt (oldRead refines T t ordinary)
        (PacketTargets.normalizedValue_limit_constant T μ t ordinary (convergence T))
  have coeff : (Q.tree.array true).coeff μ = (C.tree.array true).coeff ν := by
    apply Subtype.ext
    rw [← germ_from_coefficient_values Q μ, ← germ_from_coefficient_values C ν]
    apply Germ.coe_eq.mpr
    filter_upwards [hU.mem_nhds base] with t ht
    obtain ⟨T, ordinary⟩ := targets t ht
    have newRead := PacketTargets.normalizedValue_limit_constant T μ t ordinary (convergence T)
    rw [show T.normalizedValue μ = T.normalizedValue (ν-shift) from congrArg T.normalizedValue μshift] at newRead
    exact tendsto_nhds_unique newRead (oldRead refines T t ordinary)
  rw [← μshift]
  refine ⟨⟨firstQ, belowQ⟩, ?_⟩
  intro sign
  cases sign
  · exact pairQ.symm.trans (coeff.trans paired)
  · exact coeff

/-- The leading normalization has first paired exponent zero on the
common real room. Source: `05-elimination.tex:687–705`. -/
theorem leading_zero_of_normalized_room (D : PacketData C) (E : PacketData Q)
    (room : Q.realDomain ⊆ C.realDomain)
    (scale : ∀ x ∈ Q.realDomain, C.realScaleFunction x = Q.realScaleFunction x)
    (background : ∀ x ∈ Q.realDomain, C.realBackgroundFunction x = Q.realBackgroundFunction x)
    (ν : FlagExponent m) (first : FirstPairedExponent C ν)
    (normalized : ∀ x ∈ Q.realDomain, Q.realFunction x =
      (Real.exp (∑ j, exponentCoordinates m ν j * Q.realScaleFunction x j) : ℂ) * C.realFunction x) :
    FirstPairedExponent Q 0 ∧ ∀ sign, (Q.tree.array sign).coeff 0 = (C.tree.array sign).coeff ν := by
  simpa only [sub_self] using leading_shift_of_scaled_room D E room scale background ν ν first normalized

#print axioms leading_shift_of_scaled_room

end Hilbert16.CleanRoom.Route

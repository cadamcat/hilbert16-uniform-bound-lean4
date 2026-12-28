import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AdjacentRates
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteSensitivity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
/-!
# Absolute adjacent comparison at the actual selected joins

The stronger original background-join precision pays the finite
triangular sensitivity of every retained logarithm and scale, including
the current scale, with a common absolute exponential error.
Source: 03-separation.tex:379–433,1316–1326,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Adjacent actual logarithms and scales, including the current scale,
have an absolute exponentially small join error. The accuracy precedes
one threshold for all members, signs, joins and retained indices. -/
theorem probe_adjacent_join_decay (B : UniformPacketBounds A E)
    (η : ℝ) (hη : 0 < η) : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p (hp : p.val + 1 < m) l z,
        p ≤ l → z ∈ ((A.test i).geometry.room sign p).collar →
        H.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign p).logarithm l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).logarithm l z‖ ≤
          η * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign p).scale l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale l z‖ ≤
          η * Real.exp (-z.re) := by
  obtain ⟨D, hD, hsensitivity⟩ := probe_band_difference_multiplier F
  obtain ⟨HG, hHG, hgeometry⟩ := probe_geometry_threshold A
  obtain ⟨HU, hHU, hunit⟩ := probe_join_weighted_exponential_decay A
    B.joinPrecision B.joinPrecision_positive D hD.le B.constant B.constant_positive.le 1 zero_lt_one
  obtain ⟨HF, hHF, hfinal⟩ := probe_join_reference_decay A
    B.joinPrecision B.joinPrecision_positive (D + 3) (by linarith)
      B.constant B.constant_positive.le η hη
  let H : RateThreshold m := ⟨(HG.comparisons ++ B.threshold.comparisons) ++
    (HU.comparisons ++ HF.comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHG e he
      · exact B.threshold_expressions e he
    · rcases List.mem_append.mp he with he | he
      · exact hHU e he
      · exact hHF e he
  · intro i sign p hp l z hpl hz hready
    let next : Fin m := ⟨p.val + 1, hp⟩
    let f := (A.test i).path.referenceLog p z.re
    let V := (A.test i).path.joinCost p z.re
    let K := B.constant * Real.exp (-B.joinPrecision * V)
    have hpn : p ≤ next := by change p.val ≤ p.val + 1; omega
    have hfr := probe_collar_subset_fringe (A.test i).geometry sign p hz
    have hz' := (A.test i).geometry.fringe_overlap sign p hp hfr
    obtain ⟨horder, herr⟩ := hgeometry i sign p z hz.1
      (fun e he => hready e (List.mem_append_left _ (List.mem_append_left _ he)))
    have hbready : B.threshold.Ready (A.test i).path z.re :=
      fun e he => hready e (List.mem_append_left _ (List.mem_append_right _ he))
    have hu := hunit i sign p z hz.1
      (fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he)))
    have hf := hfinal i sign p z hz.1
      (fun e he => hready e (List.mem_append_right _ (List.mem_append_right _ he)))
    have hbackground : ∀ r : Fin m, l ≤ r →
        ‖((A.test i).geometry.determination sign p).background z r -
          ((A.test i).geometry.determination sign next).background z r‖ ≤ K := by
      intro r _
      have h := B.background_join i sign p hp r z hz hbready
      rwa [(E i).background_identity sign p r z hz.1,
        (E i).background_identity sign next r z hz'] at h
    have hmass : 0 ≤ K := mul_nonneg B.constant_positive.le (Real.exp_pos _).le
    have hlog := (hsensitivity (A.test i).path (A.test i).geometry sign sign
      p next next l l z K hz.1 hz' hpn le_rfl
      (by change p.val + 1 ≤ l.val + 1; exact Nat.add_le_add_right hpl 1)
      le_rfl horder herr hmass hbackground).1
    have hlogbound : ‖((A.test i).geometry.determination sign p).logarithm l z -
        ((A.test i).geometry.determination sign next).logarithm l z‖ ≤
        B.constant * Real.exp (D * f - B.joinPrecision * V) := by
      calc
        _ ≤ Real.exp (D * (A.test i).path.referenceLog next z.re) * K := hlog
        _ ≤ Real.exp (D * f) * K := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (horder hpn) hD.le)) hmass
        _ = _ := by dsimp only [K]; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    have hf1 : 1 < f := (A.test i).geometry.reference_positive sign p p z.re hz.1.1
    have hlogunit := hlogbound.trans hu
    have hdominate : B.constant * Real.exp (D * f - B.joinPrecision * V) ≤
        B.constant * Real.exp ((D + 3) * f - B.joinPrecision * V) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) B.constant_positive.le
    refine ⟨(hlogbound.trans hdominate).trans hf, ?_⟩
    have hleft : (((A.test i).geometry.determination sign p).logarithm l z).re ≤ f + 1 := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign p l z hpl hz.1)).2
      have ho := horder hpl
      linarith
    have hright : (((A.test i).geometry.determination sign next).logarithm l z).re ≤ f + 2 := by
      have h := (Complex.abs_re_le_norm _).trans hlogunit
      have h' := (abs_le.mp h).1
      simp only [Complex.sub_re] at h'
      linarith
    change ‖Complex.exp _ - Complex.exp _‖ ≤ _
    calc
      _ ≤ Real.exp (f + 2) * ‖((A.test i).geometry.determination sign p).logarithm l z -
          ((A.test i).geometry.determination sign next).logarithm l z‖ :=
        probe_exp_difference (hleft.trans (by linarith)) hright
      _ ≤ Real.exp (f + 2) * (B.constant * Real.exp (D * f - B.joinPrecision * V)) :=
        mul_le_mul_of_nonneg_left hlogbound (Real.exp_pos _).le
      _ = B.constant * Real.exp (f + 2 + (D * f - B.joinPrecision * V)) := by
        simp only [Real.exp_add]
        ring
      _ ≤ B.constant * Real.exp ((D + 3) * f - B.joinPrecision * V) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) B.constant_positive.le
      _ ≤ η * Real.exp (-z.re) := hf

end Hilbert16.PackageProofs.FirstLeafProbeFamilies

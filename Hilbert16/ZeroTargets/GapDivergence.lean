import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-
Zero subtrees: reference-log gaps diverge along test paths.

Mathematical names only. The finite-request gap comparisons name the
difference of two reference logarithms as a threshold expression, and
every threshold comparison diverges on each family member. Hence earlier
minus later reference logs tend to infinity: later scales are little-o of
earlier ones, absorbing fixed multiples in the growth transfer. Source:
03-separation.tex:1335–1407; gap use in 1236–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Earlier-minus-later reference logs diverge on each test path. -/
theorem gap_referenceLog_tendsto_atTop {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) {j l : Fin m} (h : j < l) :
    Tendsto (fun u => (A.test i).path.referenceLog j u
      - (A.test i).path.referenceLog l u) atTop atTop := by
  obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l h
  have hdiv := A.comparisons_diverge i e he
  rw [hexpr] at hdiv
  dsimp only [RateExpression.eval] at hdiv
  have heq : (fun u => (A.test i).path.referenceLog j u
      - (A.test i).path.referenceLog l u)
      = (fun u => (A.test i).path.referenceLog j u
        + -1 * (A.test i).path.referenceLog l u) := by
    funext u
    ring
  rw [heq]
  exact hdiv

#print axioms gap_referenceLog_tendsto_atTop

/-- Later scales are little-o of earlier scales on each test path. -/
theorem scale_ratio_tendsto_zero {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) {j l : Fin m} (h : j < l) :
    Tendsto (fun u => (A.test i).path.scale l u / (A.test i).path.scale j u)
      atTop (𝓝 0) := by
  have hgap := gap_referenceLog_tendsto_atTop A i h
  have hexp : ∀ u, (A.test i).path.scale l u / (A.test i).path.scale j u
      = Real.exp (-((A.test i).path.referenceLog j u
        - (A.test i).path.referenceLog l u)) := by
    intro u
    show Real.exp ((A.test i).path.referenceLog l u)
      / Real.exp ((A.test i).path.referenceLog j u) = _
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have heq : (fun u => (A.test i).path.scale l u / (A.test i).path.scale j u)
      = Real.exp ∘ (fun u => -((A.test i).path.referenceLog j u
        - (A.test i).path.referenceLog l u)) :=
    funext hexp
  rw [heq]
  apply Real.tendsto_exp_atBot.comp
  rw [← tendsto_neg_atTop_iff]
  simpa using hgap

#print axioms scale_ratio_tendsto_zero

/-- Later path scales are small multiples of earlier ones. -/
theorem pathScale_multiplied_littleo {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι)
    {j l : Fin m} (h : j < l) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u in atTop, (A.test i).path.scale l u
      ≤ δ * (A.test i).path.scale j u := by
  have hratio := scale_ratio_tendsto_zero A i h
  have hev : ∀ᶠ u in atTop, (A.test i).path.scale l u
      / (A.test i).path.scale j u < δ :=
    hratio.eventually (eventually_lt_nhds hδ)
  filter_upwards [hev] with u hlt
  have hpos : 0 < (A.test i).path.scale j u := by
    show 0 < Real.exp _
    exact Real.exp_pos _
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

#print axioms pathScale_multiplied_littleo

/-- Path little-o in absorb-ready multiplied form. -/
theorem pathRatio_for_absorb {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι)
    {j l : Fin m} (h : j < l) {C' K : ℝ} (hC' : 0 < C') (hK : 0 < K) :
    ∀ᶠ u in atTop, C' * (A.test i).path.scale l u
      ≤ K * (A.test i).path.scale j u := by
  have hδ : (0 : ℝ) < K / C' := div_pos hK hC'
  have hlittle := pathScale_multiplied_littleo A i h (K / C') hδ
  filter_upwards [hlittle] with u hu
  have h1 : C' * (A.test i).path.scale l u
      ≤ C' * ((K / C') * (A.test i).path.scale j u) :=
    mul_le_mul_of_nonneg_left hu hC'.le
  have h2 : C' * ((K / C') * (A.test i).path.scale j u)
      = K * (A.test i).path.scale j u := by
    have hC0 : C' ≠ 0 := ne_of_gt hC'
    field_simp
  rwa [h2] at h1

#print axioms pathRatio_for_absorb

/-- Later path scales are little-o of earlier ones on a single geometry path. -/
theorem geomPathScale_ratio_tendsto_zero {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {j l : Fin m} (h : j < l) :
    Tendsto (fun u => P.scale l u / P.scale j u) atTop (𝓝 0) := by
  have hgap := G.gap_diverges j l h
  have hexp : ∀ u, P.scale l u / P.scale j u
      = Real.exp (-(P.referenceLog j u - P.referenceLog l u)) := by
    intro u
    show Real.exp (P.referenceLog l u) / Real.exp (P.referenceLog j u) = _
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have heq : (fun u => P.scale l u / P.scale j u)
      = Real.exp ∘ (fun u => -(P.referenceLog j u - P.referenceLog l u)) :=
    funext hexp
  rw [heq]
  apply Real.tendsto_exp_atBot.comp
  rw [← tendsto_neg_atTop_iff]
  simpa using hgap

#print axioms geomPathScale_ratio_tendsto_zero

/-- Later geometry-path scales are small multiples of earlier ones. -/
theorem geomPathScale_multiplied_littleo {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P)
    {j l : Fin m} (h : j < l) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u in atTop, P.scale l u ≤ δ * P.scale j u := by
  have hratio := geomPathScale_ratio_tendsto_zero G h
  have hev : ∀ᶠ u in atTop, P.scale l u / P.scale j u < δ :=
    hratio.eventually (eventually_lt_nhds hδ)
  filter_upwards [hev] with u hlt
  have hpos : 0 < P.scale j u := by
    show 0 < Real.exp _
    exact Real.exp_pos _
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

#print axioms geomPathScale_multiplied_littleo

end Hilbert16.ZeroTargets

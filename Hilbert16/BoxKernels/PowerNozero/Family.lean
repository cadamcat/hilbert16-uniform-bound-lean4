import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.CatalogParts
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Finite families of library rooms over the compact centers

Finitely many centers carry, for both orientations, box layer specs with
library rooms whose input and parameter boxes cover the compact set of
centers.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

/-- The orientation of a Boolean index. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

theorem sgnB_sq (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> simp [sgnB]

/-- Positive functions on a finite type have a positive lower bound. -/
theorem exists_pos_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- Functions on a finite type have an upper bound. -/
theorem exists_upper {ι : Type*} [Finite ι] (f : ι → ℝ) : ∃ C, ∀ i, f i ≤ C := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
    exact ⟨f i₀, hi₀⟩

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- A finite family of library rooms over the centers. -/
structure LongFamily where
  count : ℕ
  L : Fin count → Bool → BoxLayerData N.profiles.count N.factor.ordinaryCount
  M : ∀ q σ, LayerRoom (L q σ).spec
  thr_pos : ∀ q σ, 0 < (M q σ).thr
  lib : ∀ q σ, RetestablePrimitiveLibrary (.layer (L q σ).spec ((M q σ).certificate (thr_pos q σ)))
  κ_eq : ∀ q σ, (L q σ).κ = (monoDen N : ℝ) * sgnB σ
  factor_eq : ∀ q σ, (L q σ).factor = N.factor.field
  weight_eq : ∀ q σ, (L q σ).weight = monoWeight N
  cover : ∀ c ∈ centerSet N, ∃ q, ∀ σ, |c.1 - (L q σ).stateCenter| < (M q σ).inRad ∧
    ‖c.2 - (L q σ).parameterCenter‖ < (M q σ).pSlack

theorem exists_longFamily (hlam : N.clockPower ≠ 0)
    (hX : ∀ j, ‖centerX N j‖ < 3 / 2 * N.factor.radius) : Nonempty (LongFamily N) := by
  classical
  have hroom := fun (c : ℝ × Space N.factor.ordinaryCount) (hc : c ∈ centerSet N) (σ : Bool) =>
    exists_room_lib (boxLayerAt N hlam (sgnB σ) c hc hX)
  choose M hthr _ hlib using hroom
  set U : ∀ c ∈ centerSet N, Set (ℝ × Space N.factor.ordinaryCount) := fun c hc =>
    {c' | ∀ σ, |c'.1 - c.1| < (M c hc σ).inRad ∧ ‖c'.2 - c.2‖ < (M c hc σ).pSlack} with hU
  have hUn : ∀ c (hc : c ∈ centerSet N), U c hc ∈ 𝓝 c := by
    intro c hc
    have h1 : ∀ σ, {c' : ℝ × Space N.factor.ordinaryCount | |c'.1 - c.1| < (M c hc σ).inRad ∧
        ‖c'.2 - c.2‖ < (M c hc σ).pSlack} ∈ 𝓝 c := by
      intro σ
      refine IsOpen.mem_nhds ?_ ⟨by simpa using (M c hc σ).inRad_pos,
        by simpa using (M c hc σ).pSlack_pos⟩
      exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const)
    have : U c hc = ⋂ σ, {c' : ℝ × Space N.factor.ordinaryCount | |c'.1 - c.1| < (M c hc σ).inRad ∧
        ‖c'.2 - c.2‖ < (M c hc σ).pSlack} := by
      ext c'; simp [hU]
    rw [this]
    exact Filter.iInter_mem.mpr h1
  obtain ⟨t, ht⟩ := (centerSet_isCompact N).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    L := fun q σ => boxLayerAt N hlam (sgnB σ) (e.symm q).1.1 (e.symm q).1.2 hX
    M := fun q σ => M _ (e.symm q).1.2 σ
    thr_pos := fun q σ => hthr _ (e.symm q).1.2 σ
    lib := fun q σ => Classical.choice (hlib _ (e.symm q).1.2 σ)
    κ_eq := fun q σ => rfl
    factor_eq := fun q σ => rfl
    weight_eq := fun q σ => rfl
    cover := fun c hc => ?_ }⟩
  obtain ⟨x, hxt, hcx⟩ := mem_iUnion₂.mp (ht hc)
  refine ⟨e ⟨x, hxt⟩, fun σ => ?_⟩
  generalize hy : e.symm (e ⟨x, hxt⟩) = y
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  exact hcx σ

#print axioms exists_longFamily

end Hilbert16.BoxKernels

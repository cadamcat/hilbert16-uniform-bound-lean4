import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.ZeroTargets.LeftColumns
/-!
# Left columns of a shifted copy

The safe search starts after the growth backstep inside the shifted window.
Source: 03-separation.tex:461,799–817,825–848,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private lemma shift_geometry_commonStart_eq {P₁ P₂ : FreePath F} (hpath : P₁ = P₂)
    {G₁ : AngularGeometry P₁} {G₂ : AngularGeometry P₂} (hgeom : HEq G₁ G₂) :
    G₁.commonStart = G₂.commonStart := by
  subst hpath
  cases hgeom
  rfl

private lemma shift_geometry_constant_eq {P₁ P₂ : FreePath F} (hpath : P₁ = P₂)
    {G₁ : AngularGeometry P₁} {G₂ : AngularGeometry P₂} (hgeom : HEq G₁ G₂) :
    G₁.constant = G₂.constant := by
  subst hpath
  cases hgeom
  rfl

/-- A shifted copy has safe left columns at every member. Source: 03-separation.tex:461,799–817,825–848. -/
theorem coupledLeftColumns_of_shiftCopy {G : CoupledFamily A E p ell} {B₀ : CoupledProxyFamily G}
    {g₀ : CoupledProxyGrowth G B₀} {Bk ρ : ℝ} (hw : CoupledShiftWindow G B₀ g₀ Bk ρ)
    (M : CoupledShiftCopy G B₀ g₀ Bk ρ) :
    Nonempty (CoupledLeftColumns M.coupled M.proxies M.growth) := by
  classical
  obtain ⟨c, hc, hrate, hwidth_c⟩ := hw.width
  let start : ι → ℝ := fun i => (A.test i).workingAnchor + ρ - Bk
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcommon (i : ι) : (M.family.test i).geometry.commonStart =
      (A.test i).geometry.commonStart :=
    shift_geometry_commonStart_eq (M.path i) (M.geometry i)
  have hconstlog (i : ι) : 0 < c i * Real.log 4 := mul_pos (hc i) hlog
  have hsafe_le (i : ι) : R.safeIntervalLength ≤ Bk := by
    have hwidth := hwidth_c i
    linarith [hconstlog i]
  have hstart (i : ι) : (M.family.test i).geometry.commonStart +
      M.growth.backstep ≤ start i := by
    change (M.family.test i).geometry.commonStart + M.growth.backstep ≤
      (A.test i).workingAnchor + ρ - Bk
    rw [hcommon i, M.growth_backstep]
    exact hw.growth_start i
  have hcut (i : ι) : (M.family.test i).workingAnchor - M.backstep ≤ start i := by
    exact (M.family.test i).geometry_backstep.ge.trans <|
      (le_add_of_nonneg_right M.growth.backstep_nonnegative).trans (hstart i)
  have hready (i : ι) : ∀ u, start i ≤ u →
      M.growth.far.threshold.Ready (M.family.test i).path u := by
    intro u hu
    rw [M.growth_threshold, M.path i]
    exact hw.ready i u (by dsimp only [start] at hu; linarith)
  choose col hcol_lo hcol_hi hcol_ready hsafe using fun i : ι =>
    Hilbert16.ZeroTargets.exists_safeColumn_of_ready_ray M.growth (start i) i
      (hcut i) (hstart i) (hready i)
  have hfrontier (i : ι) (z : ℂ)
      (hz : z ∈ frontier (M.proxies.domain i ∩ {w : ℂ | col i < w.re})) :
      z.re = col i ∨ M.proxies.x i z = 0 := by
    have hz₀ : z ∈ frontier (B₀.domain i ∩ {w : ℂ | col i < w.re}) := by
      simpa [M.domain_eq i] using hz
    rcases hw.frontier_clean i (col i) (hcol_lo i) z hz₀ with hcolumn | hzero
    · exact Or.inl hcolumn
    · right
      change (M.proxies.barrier i z).re = 0
      rw [M.barrier_eq]
      exact hzero
  have hcolumns : CoupledLeftColumns M.coupled M.proxies M.growth := by
    refine Hilbert16.ZeroTargets.coupledLeftColumns_of_rate_premises M.growth col start
      ?_ ?_ ?_ ?_ ?_ c hc ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      exact max_le ((hcut i).trans (hcol_lo i)) (hcol_lo i)
    · intro i
      exact (M.narrowing_start i).trans_lt ((hw.narrowing_start i).trans_le (hcol_lo i))
    · intro i
      exact (hstart i).trans (hcol_lo i)
    · intro i
      exact (hcol_hi i).trans (add_le_add (le_max_right _ _) le_rfl)
    · intro i
      change max ((M.family.test i).workingAnchor - M.backstep) (start i) +
        R.safeIntervalLength ≤ (M.family.test i).workingAnchor
      rw [max_eq_right (hcut i), M.anchor i]
      dsimp only [start]
      linarith [hsafe_le i]
    · intro i u hu
      rw [hcommon i] at hu
      rw [M.path i]
      exact hrate i u hu
    · intro i
      change c i * Real.log 4 ≤
        (M.family.test i).workingAnchor -
          max ((M.family.test i).workingAnchor - M.backstep) (start i) - R.safeIntervalLength
      rw [max_eq_right (hcut i), M.anchor i]
      dsimp only [start]
      linarith [hwidth_c i]
    · intro i left hleft
      rw [M.barrier_eq i, M.domain_eq i]
      exact hw.regular i left hleft
    · intro i u hu
      exact hcol_ready i u hu
    · intro i z hz hre
      exact hsafe i z hz hre
    · intro i z hz
      exact hfrontier i z hz
  exact ⟨hcolumns⟩

end Hilbert16.Separation

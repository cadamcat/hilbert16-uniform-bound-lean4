import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.ChildColumns.MovedChildColumns
import Hilbert16.ZeroTargets.LeftColumns
import Hilbert16.ZeroTargets.MovedChildWindow
/-!
Zero subtrees: left columns of the moved copy.
Source: 03-separation.tex:461,799–817,825–848.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {c : ℝ}
  {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}

private lemma moved_geometry_commonStart_eq {P₁ P₂ : FreePath F} (hpath : P₁ = P₂)
    {G₁ : AngularGeometry P₁} {G₂ : AngularGeometry P₂} (hgeom : HEq G₁ G₂) :
    G₁.commonStart = G₂.commonStart := by
  subst hpath
  cases hgeom
  rfl

private lemma moved_geometry_constant_eq {P₁ P₂ : FreePath F} (hpath : P₁ = P₂)
    {G₁ : AngularGeometry P₁} {G₂ : AngularGeometry P₂} (hgeom : HEq G₁ G₂) :
    G₁.constant = G₂.constant := by
  subst hpath
  cases hgeom
  rfl

/-- The window fixes the later search start. The copy keeps the original room start.
Source: 03-separation.tex:799–817,825–848. -/
theorem movedChildColumns_of_copy {I : ChildIsolation G c earlier hp}
    {B₀ : CoupledProxyFamily I.next.coupled} {g₀ : CoupledProxyGrowth I.next.coupled B₀}
    {B a : ℝ} (hw : MovedChildWindow I B₀ g₀ B a) (M : MovedChildCopy I B₀ g₀ B a)
    (width : I.next.request.safeIntervalLength + I.next.test.geometry.constant * Real.log 4 +
      g₀.backstep ≤ B) :
    Nonempty (MovedChildColumns I) := by
  let T := M.family.test ()
  have hpath : T.path = I.next.test.path := M.path
  have hcommon : T.geometry.commonStart = I.next.test.geometry.commonStart :=
    moved_geometry_commonStart_eq hpath M.geometry
  have hconstant : T.geometry.constant = I.next.test.geometry.constant :=
    moved_geometry_constant_eq hpath M.geometry
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hconstlog : 0 < I.next.test.geometry.constant * Real.log 4 :=
    mul_pos I.next.test.geometry.constant_positive hlog
  have hBpos : 0 < B := by
    have hlen := I.next.request.safeIntervalLength_positive
    linarith [hw.width]
  have hsafe_le : I.next.request.safeIntervalLength ≤ B := by
    linarith [hw.width, hconstlog]
  have hstart : T.geometry.commonStart + M.growth.backstep ≤ a - B := by
    rw [hcommon, M.growth_backstep]
    exact hw.growth_start
  have hcut : T.workingAnchor - M.backstep ≤ a - B := by
    exact T.geometry_backstep.ge.trans <|
      (le_add_of_nonneg_right M.growth.backstep_nonnegative).trans hstart
  have hready : ∀ u, a - B ≤ u → M.growth.far.threshold.Ready T.path u := by
    intro u hu
    rw [M.growth_threshold, hpath]
    exact hw.ready u (by linarith)
  obtain ⟨col, hcol_lo, hcol_hi, hcol_ready, hsafe⟩ :=
    exists_safeColumn_of_ready_ray M.growth (a - B) () hcut hstart hready
  have hcol_lo' : a - B ≤ col := hcol_lo
  have hcol_hi' : col ≤ a - B + I.next.request.safeIntervalLength := by
    change col ≤ a - B + I.next.request.safeIntervalLength at hcol_hi
    exact hcol_hi
  have hfrontier (z : ℂ)
      (hz : z ∈ frontier (M.proxies.domain () ∩ {w : ℂ | col < w.re})) :
      z.re = col ∨ M.proxies.x () z = 0 := by
    have hz₀ : z ∈ frontier (B₀.domain () ∩ {w : ℂ | col < w.re}) := by
      simpa [M.domain_eq] using hz
    rcases hw.frontier_clean col hcol_lo' z hz₀ with hcolumn | hzero
    · exact Or.inl hcolumn
    · right
      change (M.proxies.barrier () z).re = 0
      change (B₀.barrier () z).re = 0 at hzero
      rw [← M.barrier_eq] at hzero
      exact hzero
  have hcolumns : CoupledLeftColumns M.coupled M.proxies M.growth := by
    refine coupledLeftColumns_of_premises M.growth (fun _ => col) (fun _ => a - B)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      exact max_le (hcut.trans hcol_lo) hcol_lo
    · intro i
      exact M.narrowing_start.trans_lt (hw.narrowing_start.trans_le hcol_lo)
    · intro i
      exact hstart.trans hcol_lo
    · intro i
      exact hcol_hi'.trans (add_le_add (le_max_right _ _) le_rfl)
    · intro i
      change max (T.workingAnchor - M.backstep) (a - B) + I.next.request.safeIntervalLength ≤
        T.workingAnchor
      rw [max_eq_right hcut, M.anchor]
      linarith
    · intro i
      change T.geometry.constant * Real.log 4 ≤
        T.workingAnchor - max (T.workingAnchor - M.backstep) (a - B) -
          I.next.request.safeIntervalLength
      rw [max_eq_right hcut, M.anchor, hconstant]
      linarith [hw.width]
    · intro i left hleft
      rw [M.barrier_eq, M.domain_eq]
      exact hw.regular left hleft
    · intro i u hu
      exact hcol_ready u hu
    · intro i z hz hre
      exact hsafe z hz hre
    · intro i z hz
      exact hfrontier z hz
  have hanchor : I.next.test.workingAnchor ≤ T.workingAnchor := by
    rw [M.anchor]
    linarith [hw.anchor_le, hBpos]
  exact ⟨{
    backstep := M.backstep
    backstep_le := M.backstep_le
    family := M.family
    evaluation := M.evaluation
    path := M.path
    anchor := hanchor
    coupled := M.coupled
    control := M.control
    proxies := M.proxies
    growth := M.growth
    columns := hcolumns
    prelim := M.prelim
    upgrade_back := M.upgrade_back
  }⟩

end Hilbert16.ZeroTargets

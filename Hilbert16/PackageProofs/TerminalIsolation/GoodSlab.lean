import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.InnerBandCoverage
/-!
# Closure and frontier of the terminal good-contour slab

Beyond a strict left column, closure points satisfy the closed contour
inequalities. Frontier points lie on that column or on a good contour.
Source: 03-separation.tex:462–475,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem terminalGoodSlab_closure_frontier {P : FreePath F} (geom : AngularGeometry P) (q : Fin m)
    {a : ℝ} (ha : geom.commonStart < a) :
    (∀ z ∈ closure (terminalGoodSlab geom q a),
      a ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) ∧
    (∀ z ∈ frontier (terminalGoodSlab geom q a),
      z.re = a ∨ ∃ sign, signedHeight sign z = (geom.room sign q).good z.re) := by
  classical
  let cut := terminalGoodSlab geom q a
  have hcut : cut = {z : ℂ | a < z.re} ∩
      ⋂ sign : Bool, {z | signedHeight sign z < (geom.room sign q).good z.re} := by
    ext z
    simp only [cut, terminalGoodSlab, terminalGoodDomain, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨⟨_, hgood⟩, hreal⟩
      exact ⟨hreal, hgood⟩
    · rintro ⟨hreal, hgood⟩
      exact ⟨⟨ha.trans hreal, hgood⟩, hreal⟩
  have hopen : IsOpen cut := by
    rw [hcut]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_iInter_of_finite fun sign : Bool =>
        isOpen_lt (continuous_const.mul Complex.continuous_im)
          ((geom.room sign q).continuous_good.comp Complex.continuous_re))
  have hleft {z : ℂ} (hz : z ∈ closure cut) : a ≤ z.re := by
    exact closure_lt_subset_le continuous_const Complex.continuous_re
      (closure_mono inter_subset_right hz)
  have hgood {z : ℂ} (hz : z ∈ closure cut) (sign : Bool) :
      signedHeight sign z ≤ (geom.room sign q).good z.re := by
    have hsubset : cut ⊆ {w : ℂ |
        signedHeight sign w < (geom.room sign q).good w.re} := by
      intro w hw
      have hw' : w ∈ {z : ℂ | a < z.re} ∩
          ⋂ s : Bool, {z | signedHeight s z < (geom.room s q).good z.re} := by
        rw [← hcut]
        exact hw
      exact Set.mem_iInter.mp hw'.2 sign
    exact closure_lt_subset_le
      (continuous_const.mul Complex.continuous_im)
      ((geom.room sign q).continuous_good.comp Complex.continuous_re)
      (closure_mono hsubset hz)
  refine ⟨?_, ?_⟩
  · intro z hz
    exact ⟨hleft hz, fun sign => hgood hz sign⟩
  · intro z hz
    have hzcl : z ∈ closure cut := frontier_subset_closure hz
    have hnot : z ∉ cut := by
      rw [hopen.frontier_eq] at hz
      exact hz.2
    by_cases hre : z.re = a
    · exact Or.inl hre
    · right
      have hreal : a < z.re := lt_of_le_of_ne (hleft hzcl) (Ne.symm hre)
      have hnotGood : ¬ ∀ sign,
          signedHeight sign z < (geom.room sign q).good z.re := by
        intro hstrict
        apply hnot
        rw [hcut]
        exact ⟨hreal, Set.mem_iInter.mpr hstrict⟩
      push Not at hnotGood
      rcases hnotGood with ⟨sign, hreverse⟩
      exact ⟨sign, le_antisymm (hgood hzcl sign) hreverse⟩


/-- Closure points retain an actual band, its path membership and a fixed
strip bound; coverage does not require smoothness at any old boundary. -/
theorem terminalGoodSlab_closure_coverage {P : FreePath F} (geometry : AngularGeometry P)
    (p : Fin m) {left : ℝ} (hleft : geometry.commonStart < left)
    {z : ℂ} (hz : z ∈ closure (terminalGoodSlab geometry p left)) :
    left ≤ z.re ∧
      (∀ sign, signedHeight sign z ≤ (geometry.room sign p).good z.re) ∧
      |z.im| ≤ geometry.constant ^ 2 ∧ z ∈ P.domain ∧
      z ∈ fullCoupledDomain geometry p := by
  obtain ⟨hre, hgood⟩ := (terminalGoodSlab_closure_frontier geometry p hleft).1 z hz
  have hstart := hleft.trans_le hre
  obtain ⟨sign, j, _, _, hband, _, hcoupled⟩ :=
    terminalGood_band_piece geometry p hstart hgood
  exact ⟨hre, hgood, terminalGood_im_bound geometry p hstart hgood,
    geometry.path_domain sign j hband, sign, hcoupled⟩

end Hilbert16.PackageProofs.TerminalIsolation

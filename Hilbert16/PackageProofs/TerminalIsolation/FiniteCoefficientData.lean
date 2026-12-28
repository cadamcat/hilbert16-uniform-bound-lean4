import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CoefficientJetBounds
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.Retest.FormalArray
/-!
# Finite coefficient bounds and positive transition gaps

Left-finiteness gives one finite set of relevant coefficients. The common
compact ordinary room bounds their requested independent jets, and the
finite positive gaps have a positive minimum.
Source: 03-separation.tex:1080–1094,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The actual transition request and its compact coefficient room supply
both a finite jet majorant and a strictly positive suppression gap. -/
theorem exists_terminal_finite_coefficient_data {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (sign : Bool)
    (htransition : ∃ budget, a < budget ∧
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
        G.request.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ G.request.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell p c)).domain) :
    ∃ (budget : ℝ) (K : Set (ComplexSpace n)) (J : Finset ℝ) (B gap : ℝ),
      a < budget ∧
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
        G.request.transitions ∧
      IsCompact K ∧ G.request.ordinary.larger ⊆ K ∧
      (∀ c, c ∈ J ↔ c = a ∨
        c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 budget + 1) ∧
      (∀ c ∈ J, K ⊆ (C.coefficient sign (Function.update ell p c)).domain) ∧
      0 ≤ B ∧
      (∀ c ∈ J, ∀ word ∈ G.request.derivatives, ∀ x : ComplexSpace (n + k),
        terminalOrdinaryProjection x ∈ K →
        ‖complexIndependentJet word
          (fun y => (C.coefficient sign (Function.update ell p c)).value
            (terminalOrdinaryProjection y)) x‖ ≤ B) ∧
      0 < gap ∧ gap ≤ budget - a ∧ ∀ c ∈ J, a < c → gap ≤ c - a := by
  classical
  obtain ⟨budget, hab, hrequest, K, hK, hroom, hdomain⟩ := htransition
  let bounded : Set ℝ := C.tree.children sign p (prefixCoefficients ell p) ∩
    Set.Iio (max 0 budget + 1)
  have hfinite : bounded.Finite := by
    apply (C.tree.children_left_finite sign p (prefixCoefficients ell p)
      (max 0 budget + 1)).subset
    intro c hc
    change c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
      c < max 0 budget + 1 at hc
    exact ⟨hc.1, hc.2.le⟩
  let J : Finset ℝ := insert a hfinite.toFinset
  have hJ (c : ℝ) : c ∈ J ↔ c = a ∨
      c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 budget + 1 := by
    simp only [J, Finset.mem_insert, hfinite.mem_toFinset, bounded, Set.mem_inter_iff,
      Set.mem_Iio]
  have hdomains : ∀ c ∈ J, K ⊆ (C.coefficient sign (Function.update ell p c)).domain := by
    intro c hc
    rcases (hJ c).mp hc with hca | hc
    · subst c
      exact hdomain a (Or.inl rfl) (by linarith [le_max_right (0 : ℝ) budget])
    · exact hdomain c (Or.inr hc.1) hc.2
  let germ : ℝ → ComplexOrdinaryGerm b := fun c =>
    (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c))
  let coeff : ∀ c, OrdinaryCoefficient n b (germ c) := fun c =>
    C.coefficient sign (Function.update ell p c)
  obtain ⟨B, hB, hbound⟩ := terminalFiniteCoefficient_jet_majorant coeff hK J
    G.request.derivatives hdomains
  let later : Finset ℝ := J.filter (fun c => a < c)
  let gaps : Finset ℝ := insert (budget - a) (later.image (fun c => c - a))
  have hnonempty : gaps.Nonempty := ⟨budget - a, Finset.mem_insert_self _ _⟩
  let gap : ℝ := gaps.min' hnonempty
  have hgap : 0 < gap := by
    change 0 < gaps.min' hnonempty
    have hmem := Finset.min'_mem gaps hnonempty
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · rw [heq]
      exact sub_pos.mpr hab
    · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact sub_pos.mpr (Finset.mem_filter.mp hc).2
  refine ⟨budget, K, J, B, gap, hab, hrequest, hK, hroom, hJ, hdomains,
    hB, hbound, hgap, ?_, ?_⟩
  · exact Finset.min'_le gaps (budget - a) (Finset.mem_insert_self _ _)
  · intro c hc hac
    apply Finset.min'_le gaps (c - a)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩, rfl⟩)

end Hilbert16.PackageProofs.TerminalIsolation

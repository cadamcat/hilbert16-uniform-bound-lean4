import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CoefficientJetBounds
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.Retest.FormalArray
/-!
# Fixed finite terminal coefficient data

The request fixes both transition budgets and all derivative words before
any test is chosen. Compact coefficient rooms give common value and jet
majorants; finite positive gaps have a common positive minimum.
Source: 03-separation.tex:1065–1116,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The request's actual transition supplies finite coefficient data without
selecting a history or a member-dependent constant. -/
theorem leaf_terminal_finite_coefficient_data {p : Fin m} {ell : Space m}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (a : ℝ) (sign : Bool)
    (htransition : ∃ budget, a < budget ∧
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
        R.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ R.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell p c)).domain) :
    ∃ (budget : ℝ) (K : Set (ComplexSpace n)) (J : Finset ℝ) (B gap : ℝ),
      a < budget ∧
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
        R.transitions ∧
      IsCompact K ∧ R.ordinary.larger ⊆ K ∧
      (∀ c, c ∈ J ↔ c = a ∨
        c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 budget + 1) ∧
      (∀ c ∈ J, K ⊆ (C.coefficient sign (Function.update ell p c)).domain) ∧
      0 ≤ B ∧
      (∀ c ∈ J, ∀ t ∈ K,
        ‖(C.coefficient sign (Function.update ell p c)).value t‖ ≤ B) ∧
      (∀ c ∈ J, ∀ word ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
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
    (insert [] R.derivatives) hdomains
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
    hB, ?_, ?_, hgap, ?_, ?_⟩
  · intro c hc t ht
    have hproj : terminalOrdinaryProjection (Fin.append t (0 : Fin k → ℂ)) = t := by
      funext j
      simp [terminalOrdinaryProjection, terminalOrdinaryProjectionCLM]
    have h := hbound c hc [] (Finset.mem_insert_self _ _) (Fin.append t (0 : Fin k → ℂ))
      (by rw [hproj]; exact ht)
    simpa only [complexIndependentJet, hproj] using h
  · intro c hc word hw x hx
    exact hbound c hc word (Finset.mem_insert_of_mem hw) x hx
  · exact Finset.min'_le gaps (budget - a) (Finset.mem_insert_self _ _)
  · intro c hc hac
    apply Finset.min'_le gaps (c - a)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩, rfl⟩)


/-- Both signs share one coefficient bound and one positive gap, chosen
before any member, point, derivative word or local reading varies. -/
theorem leaf_common_terminal_finite_data {p : Fin m} {ell : Space m}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (a : ℝ)
    (transitions : ∀ sign, ∃ budget, a < budget ∧
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈ R.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ R.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell p c)).domain) :
    ∃ (budget : Bool → ℝ) (K : Bool → Set (ComplexSpace n))
      (J : Bool → Finset ℝ) (B gap : ℝ),
      0 ≤ B ∧ 0 < gap ∧ ∀ sign,
        a < budget sign ∧
        (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m) ∈ R.transitions ∧
        IsCompact (K sign) ∧ R.ordinary.larger ⊆ K sign ∧
        (∀ c, c ∈ J sign ↔ c = a ∨
          c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 (budget sign) + 1) ∧
        (∀ c ∈ J sign, K sign ⊆ (C.coefficient sign (Function.update ell p c)).domain) ∧
        (∀ c ∈ J sign, ∀ t ∈ K sign,
          ‖(C.coefficient sign (Function.update ell p c)).value t‖ ≤ B) ∧
        (∀ c ∈ J sign, ∀ word ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
          terminalOrdinaryProjection x ∈ K sign →
          ‖complexIndependentJet word
            (fun y => (C.coefficient sign (Function.update ell p c)).value
              (terminalOrdinaryProjection y)) x‖ ≤ B) ∧
        gap ≤ budget sign - a ∧ ∀ c ∈ J sign, a < c → gap ≤ c - a := by
  classical
  choose budget K J B gap hab hrequest hK hroom hJ hdomain hB hvalue hjet
    hgap hbudget hchild using fun sign =>
      leaf_terminal_finite_coefficient_data C R a sign (transitions sign)
  let bound := max (B true) (B false)
  let delta := min (gap true) (gap false)
  have hb (sign : Bool) : B sign ≤ bound := by
    cases sign
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hg (sign : Bool) : delta ≤ gap sign := by
    cases sign
    · exact min_le_right _ _
    · exact min_le_left _ _
  refine ⟨budget, K, J, bound, delta, (hB true).trans (hb true),
    lt_min (hgap true) (hgap false), ?_⟩
  intro sign
  exact ⟨hab sign, hrequest sign, hK sign, hroom sign, hJ sign, hdomain sign,
    fun c hc t ht => (hvalue sign c hc t ht).trans (hb sign),
    fun c hc word hw x hx => (hjet sign c hc word hw x hx).trans (hb sign),
    (hg sign).trans (hbudget sign), fun c hc hac => (hg sign).trans (hchild sign c hc hac)⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies

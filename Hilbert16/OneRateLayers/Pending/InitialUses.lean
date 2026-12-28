import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The finite list of main raw occurrences -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

open Classical in
/-- The labels read by a main raw estimate, including each owned main use.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
def requestedMainLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels ∪ ((R.domainUses.filter fun v => decide (v.backgroundNode = none ∧ v.Owned)).map
    fun v => (v.sign, v.label)).toFinset

/-- A finite raw index comes from a listed label or from its own selected use. -/
theorem mem_requestedMainLabels {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m} :
    (sign, α) ∈ requestedMainLabels R ↔ R.RequestedMainLabel sign α := by
  classical
  simp only [requestedMainLabels, PacketRequest.RequestedMainLabel, Finset.mem_union,
    List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v, ⟨asked, main, owned⟩, eq⟩
    exact ⟨v, asked, main, congrArg Prod.fst eq, congrArg Prod.snd eq, owned⟩
  · rintro ⟨v, asked, main, rfl, rfl, owned⟩
    exact ⟨v, ⟨asked, main, owned⟩, rfl⟩

/-- If a request explicitly lists each main use, requested main labels are listed. -/
theorem listed_main_label {R : PacketRequest m n k b}
    (uses : ∀ v ∈ R.domainUses, v.backgroundNode = none → (v.sign, v.label) ∈ R.labels)
    {s : Bool} {α : PacketLabel m} (h : R.RequestedMainLabel s α) :
    (s, α) ∈ R.labels := by
  rcases h with label | ⟨v, hv, hn, rfl, rfl, _⟩
  · exact label
  · exact uses v hv hn

#print axioms mem_requestedMainLabels

end Hilbert16.OneRateLayers

import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorTree
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalSources
import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Validity of the actual finite analytic source domain lists -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

private theorem pktWindow_valid (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.transitionWindowDomains D t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  classical
  rw [PacketRequest.transitionWindowDomains] at hU
  split at hU
  · rename_i hfin
    rw [Finset.mem_toList, hfin.mem_toFinset] at hU
    obtain ⟨sign, α, hα, a, _, _, rfl⟩ := hU
    exact ⟨(D.coefficient sign (α.terminalExponent hα)).domain_open.mem_nhds
        (D.coefficient sign (α.terminalExponent hα)).contains_germ,
      (D.coefficient sign (α.terminalExponent hα)).domain_open⟩
  · simp at hU

private theorem labelTerminal_valid (D : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.labelTerminalDomains D x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  by_cases h : x.2.1 = Fin.last m
  · rw [PacketRequest.labelTerminalDomains, dite_eq_left h, List.mem_singleton] at hU
    subst hU
    exact ⟨(D.coefficient x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
        (D.coefficient x.1 (x.2.terminalExponent h)).contains_germ,
      (D.coefficient x.1 (x.2.terminalExponent h)).domain_open⟩
  · rw [PacketRequest.labelTerminalDomains, dite_eq_right h] at hU
    simp at hU

private theorem baseTransition_valid (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseTransition D ItemDomainLists.empty t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  unfold ItemDomainLists.baseTransition at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hW | hD
    · exact pktWindow_valid D t U hW
    · exact ⟨D.transitionDomains_nhds t U hD, D.transitionDomains_open t U hD⟩
  · simp [ItemDomainLists.empty] at hU

private theorem baseLabel_valid (D : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseLabel D ItemDomainLists.empty x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  unfold ItemDomainLists.baseLabel at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hW | hD
    · exact labelTerminal_valid D x U hW
    · exact ⟨D.labelDomains_nhds x U hD, D.labelDomains_open x U hD⟩
  · simp [ItemDomainLists.empty] at hU

private theorem baseUse_valid (D : PacketCore Tag F n b) (u : PacketDomainUse m)
    (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseUse D ItemDomainLists.empty u) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  unfold ItemDomainLists.baseUse at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hW | hD
    · exact labelTerminal_valid D (u.sign, u.label) U hW
    · exact ⟨D.useDomains_nhds u U hD, D.useDomains_open u U hD⟩
  · simp [ItemDomainLists.empty] at hU

private theorem analyticTerminalArgumentDomain_valid (H : RegularPacketOperation A B)
    (x : Bool × PacketLabel m) :
    analyticTerminalArgumentDomain H x ∈ 𝓝 (fun j => (b j : ℂ)) ∧
      IsOpen (analyticTerminalArgumentDomain H x) := by
  by_cases h : x.2.1 = Fin.last m
  · unfold analyticTerminalArgumentDomain
    rw [dite_eq_left h]
    exact ⟨(analyticTerminalCoefficient H x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
        (analyticTerminalCoefficient H x.1 (x.2.terminalExponent h)).contains_germ,
      (analyticTerminalCoefficient H x.1 (x.2.terminalExponent h)).domain_open⟩
  · unfold analyticTerminalArgumentDomain
    rw [dite_eq_right h]
    exact ⟨univ_mem, isOpen_univ⟩

private theorem analyticTerminalUseArgumentDomain_valid (H : RegularPacketOperation A B)
    (u : PacketDomainUse m) :
    analyticTerminalUseArgumentDomain H u ∈ 𝓝 (fun j => (b j : ℂ)) ∧
      IsOpen (analyticTerminalUseArgumentDomain H u) := by
  unfold analyticTerminalUseArgumentDomain
  cases u.backgroundNode with
  | some _ => exact ⟨univ_mem, isOpen_univ⟩
  | none => exact analyticTerminalArgumentDomain_valid H (u.sign, u.label)

private theorem analyticSourceLabelDomains_valid (H : RegularPacketOperation A B)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (hU : U ∈ analyticSourceLabelDomains H x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  unfold analyticSourceLabelDomains at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨y, _, hU⟩ := List.mem_flatMap.mp hU
    unfold analyticDomainBaseLabel at hU
    obtain ⟨Q, _, hU⟩ := List.mem_flatMap.mp hU
    exact baseLabel_valid Q y U hU
  · simp only [List.mem_singleton] at hU
    subst hU
    exact analyticTerminalArgumentDomain_valid H x

private theorem analyticSourceUseDomains_valid (H : RegularPacketOperation A B)
    (u : PacketDomainUse m) (U : Set (ComplexSpace n))
    (hU : U ∈ analyticSourceUseDomains H u) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  unfold analyticSourceUseDomains at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨y, _, hU⟩ := List.mem_flatMap.mp hU
    unfold analyticDomainBaseUse at hU
    obtain ⟨Q, _, hU⟩ := List.mem_flatMap.mp hU
    exact baseUse_valid Q y U hU
  · simp only [List.mem_singleton] at hU
    subst hU
    exact analyticTerminalUseArgumentDomain_valid H u

private theorem analyticSourceTransitionDomains_valid (H : RegularPacketOperation A B)
    (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ analyticSourceTransitionDomains H t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U := by
  unfold analyticSourceTransitionDomains at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · unfold analyticDomainBaseTransition at hU
      obtain ⟨Q, _, hU⟩ := List.mem_flatMap.mp hU
      exact baseTransition_valid Q t U hU
    · exact analyticSourceLabelDomains_valid H (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) U hU
  · obtain ⟨u, _, hU⟩ := List.mem_flatMap.mp hU
    exact analyticSourceUseDomains_valid H u U hU

private theorem pktWindow_budget_mono (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains D t) :
    U ∈ PacketRequest.transitionWindowDomains D { t with budget := B } := by
  have hfin := PacketRequest.transitionWindowDomains_finite D { t with budget := B }
  have hfin' := PacketRequest.transitionWindowDomains_finite D t
  unfold PacketRequest.transitionWindowDomains at hU ⊢
  rw [dite_eq_left hfin]
  rw [dite_eq_left hfin'] at hU
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hU ⊢
  obtain ⟨sign, α, hα, a, ha, hcond, rfl⟩ := hU
  refine ⟨sign, α, hα, a, ?_, hcond, rfl⟩
  show a < max 0 B + 1
  exact lt_of_lt_of_le ha (by linarith [max_le_max (le_refl (0 : ℝ)) hB])

private theorem baseTransition_budget_mono (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseTransition D ItemDomainLists.empty t) :
    U ∈ ItemDomainLists.baseTransition D ItemDomainLists.empty { t with budget := B } := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hW | hD
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (pktWindow_budget_mono D t B hB U hW))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (D.transitionDomains_budget t B U hB hD))))
  · simp [ItemDomainLists.empty] at hU

private theorem analyticDomainBaseTransition_budget_mono (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ analyticDomainBaseTransition A t) :
    U ∈ analyticDomainBaseTransition A { t with budget := B } := by
  unfold analyticDomainBaseTransition at hU ⊢
  obtain ⟨Q, hQ, hU⟩ := List.mem_flatMap.mp hU
  exact List.mem_flatMap.mpr ⟨Q, hQ, baseTransition_budget_mono Q t B hB U hU⟩

private theorem sourcePrefix_terms_budgetMono {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M M' : ℝ} (h : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α M').cutoff := by
    show max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0 : ℝ)) h
    linarith
  obtain ⟨h1, h2⟩ := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  exact ((sourcePrefixTruncation T sign j α M').exact_terms a).mpr ⟨h1, lt_of_lt_of_le h2 hc⟩

private theorem analyticDomainFringeUses_budget_mono (H : RegularPacketOperation A B)
    (t : TransitionRequest m) (M : ℝ) (hM : t.budget ≤ M) (u : PacketDomainUse m)
    (hu : u ∈ analyticDomainFringeUses H t) :
    u ∈ analyticDomainFringeUses H { t with budget := M } := by
  unfold analyticDomainFringeUses at hu ⊢
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  have ha' : a ∈ (sourcePrefixTruncation (rawAnalyticPacketTree H) t.sign t.band t.prefixValues M).terms :=
    sourcePrefix_terms_budgetMono hM (Finset.mem_toList.mp ha)
  exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha', rfl⟩

private theorem analyticSourceTransitionDomains_budget_mono (H : RegularPacketOperation A B)
    (t : TransitionRequest m) (M : ℝ) (U : Set (ComplexSpace n)) (hM : t.budget ≤ M)
    (hU : U ∈ analyticSourceTransitionDomains H t) :
    U ∈ analyticSourceTransitionDomains H { t with budget := M } := by
  unfold analyticSourceTransitionDomains at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (analyticDomainBaseTransition_budget_mono t M hM U hU))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hU)))
  · obtain ⟨u, hu, hUu⟩ := List.mem_flatMap.mp hU
    exact List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨u, analyticDomainFringeUses_budget_mono H t M hM u hu, hUu⟩))

/- Proof sketch. Unpack append/flatMap/map membership and use each original
core's item-domain openness/neighbourhood clauses, or its coefficient domain.
The selected terminal coefficient is open and contains the ordinary germ.
For budgets use transitionWindowDomains_finite and max monotonicity, the
original transitionDomains_budget, and sourcePrefixTruncation.exact_terms to
retain each old child in the enlarged finite window. No test is selected.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158,623–652. -/
/-- All computed raw-source domain lists are open germ neighbourhoods;
transition lists retain their entries when only the budget grows. -/
theorem analyticSourceDomainLists_valid (H : RegularPacketOperation A B) :
    (∀ t U, U ∈ analyticSourceTransitionDomains H t →
      U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U) ∧
    (∀ x U, U ∈ analyticSourceLabelDomains H x →
      U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U) ∧
    (∀ u U, U ∈ analyticSourceUseDomains H u →
      U ∈ 𝓝 (fun j => (b j : ℂ)) ∧ IsOpen U) ∧
    (∀ t M U, t.budget ≤ M → U ∈ analyticSourceTransitionDomains H t →
      U ∈ analyticSourceTransitionDomains H { t with budget := M }) := by
  refine ⟨fun t U => analyticSourceTransitionDomains_valid H t U,
          fun x U => analyticSourceLabelDomains_valid H x U,
          fun u U => analyticSourceUseDomains_valid H u U,
          fun t M U hM => analyticSourceTransitionDomains_budget_mono H t M U hM⟩

end Hilbert16.AnalyticOperations

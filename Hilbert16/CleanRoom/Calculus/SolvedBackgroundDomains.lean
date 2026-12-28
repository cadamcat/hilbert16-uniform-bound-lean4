import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # The background domains of the items of a core

A transition of a core may use, in each background atlas, the terminal children below its budget at the zero prefix and at its own
prefix; a use on a background node uses its terminal label there. The domains of the coefficients of these labels, in their own
background atlases, are finitely many open neighbourhoods of the ordinary point, and they grow with the budget. When they are among the
domains listed for the items of the core, a room which fits the new items of a request also fits their background labels.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–57,141–158,280–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem child_last {j : Fin m} {α : Space j.val} {a : ℝ} (h : j.val + 1 = m) : (PacketLabel.child j α a).1 = Fin.last m :=
  Fin.ext h

open Classical in
/-- The coefficient domains of the terminal background children which a transition may use below its budget: at the zero prefix of
every band and at its own prefix, in every background atlas. -/
def backgroundChildDomains (K : PacketCore T F n b) (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  ((List.finRange m).flatMap fun l => [true, false].flatMap fun sign => (List.finRange m).flatMap fun j =>
    if h : j.val + 1 = m then
      (sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).terms.toList.map fun a =>
        ((K.backgroundAtlas l).coefficient sign ((PacketLabel.child j 0 a).terminalExponent (child_last h))).domain
    else []) ++
  (List.finRange m).flatMap fun l =>
    if h : t.band.val + 1 = m then
      (sourcePrefixTruncation (K.backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget).terms.toList.map fun a =>
        ((K.backgroundAtlas l).coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent
          (child_last h))).domain
    else []

open Classical in
/-- The coefficient domain of the terminal label of a use on a background node, in the atlas of the node. -/
def backgroundUseDomains (K : PacketCore T F n b) (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  (List.finRange m).flatMap fun l =>
    if h : u.backgroundNode = some l ∧ u.label.1 = Fin.last m then
      [((K.backgroundAtlas l).coefficient u.sign (u.label.terminalExponent h.2)).domain]
    else []

variable {K : PacketCore T F n b}

theorem mem_terms_iff {N : ℕ} {c : Space N} {T' : PacketTree m N c} {sign : Bool} {j : Fin m} {α : Space j.val} {M a : ℝ} :
    a ∈ (sourcePrefixTruncation T' sign j α M).terms ↔ a ∈ T'.children sign j α ∧ a < max 0 M + 1 :=
  (sourcePrefixTruncation T' sign j α M).exact_terms a

/-- Every background domain of a transition is the domain of a background coefficient. -/
theorem exists_of_mem_backgroundChildDomains {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (h : U ∈ backgroundChildDomains K t) : ∃ (l : Fin m) (sign : Bool) (ν : Space m), U = ((K.backgroundAtlas l).coefficient sign ν).domain := by
  classical
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨sign, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hj
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
      exact ⟨l, sign, _, rfl⟩
    · exact (List.not_mem_nil h).elim
  · obtain ⟨l, -, h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hj
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
      exact ⟨l, t.sign, _, rfl⟩
    · exact (List.not_mem_nil h).elim

/-- Every background domain of a use is the domain of a background coefficient. -/
theorem exists_of_mem_backgroundUseDomains {u : PacketDomainUse m} {U : Set (ComplexSpace n)}
    (h : U ∈ backgroundUseDomains K u) : ∃ (l : Fin m) (sign : Bool) (ν : Space m), U = ((K.backgroundAtlas l).coefficient sign ν).domain := by
  classical
  obtain ⟨l, -, h⟩ := List.mem_flatMap.mp h
  split_ifs at h with hl
  · exact ⟨l, u.sign, _, List.mem_singleton.mp h⟩
  · exact (List.not_mem_nil h).elim

theorem backgroundDomain_nhds {U : Set (ComplexSpace n)} (h : ∃ (l : Fin m) (sign : Bool) (ν : Space m), U = ((K.backgroundAtlas l).coefficient sign ν).domain) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  obtain ⟨l, sign, ν, rfl⟩ := h
  exact ((K.backgroundAtlas l).coefficient sign ν).domain_open.mem_nhds ((K.backgroundAtlas l).coefficient sign ν).contains_germ

theorem backgroundDomain_open {U : Set (ComplexSpace n)} (h : ∃ (l : Fin m) (sign : Bool) (ν : Space m), U = ((K.backgroundAtlas l).coefficient sign ν).domain) :
    IsOpen U := by
  obtain ⟨l, sign, ν, rfl⟩ := h
  exact ((K.backgroundAtlas l).coefficient sign ν).domain_open

/-- The background domains of a transition grow with its budget. -/
theorem backgroundChildDomains_budget {t : TransitionRequest m} {B : ℝ} (le : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (h : U ∈ backgroundChildDomains K t) : U ∈ backgroundChildDomains K { t with budget := B } := by
  classical
  have cut : max 0 t.budget + 1 ≤ max 0 B + 1 := by
    have := max_le_max (le_refl (0 : ℝ)) le
    linarith
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
    obtain ⟨sign, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj', h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hj
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      have ha' := mem_terms_iff.mp (Finset.mem_toList.mp ha)
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨sign, hs, List.mem_flatMap.mpr ⟨j, hj', ?_⟩⟩⟩)
      rw [dif_pos hj]
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨ha'.1, ha'.2.trans_le cut⟩), rfl⟩
    · exact (List.not_mem_nil h).elim
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hj
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      have ha' := mem_terms_iff.mp (Finset.mem_toList.mp ha)
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)
      rw [dif_pos hj]
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨ha'.1, ha'.2.trans_le cut⟩), rfl⟩
    · exact (List.not_mem_nil h).elim

/-- A room which fits the new items of a request, whose listed domains contain the background domains of the items, fits their
background labels. -/
theorem backgroundRoomFits_of_fits {R R' R'' : PacketRequest m n k b} (fit : OrdinaryRoomFits K R R'')
    (transitions : R''.transitions = R'.transitions) (uses : R''.domainUses = R'.domainUses)
    (htr : ∀ t, ∀ U ∈ backgroundChildDomains K t, U ∈ K.transitionDomains t)
    (hus : ∀ u, ∀ U ∈ backgroundUseDomains K u, U ∈ K.useDomains u)
    (activated : ∀ t ∈ R.transitions, ∀ l sign, t ∈ R'.transitions →
      R.ActivatesBackgroundTransition R' l sign t →
      ∀ a : ℝ, a < max 0 t.budget + 1 →
      a ∈ (K.backgroundAtlas l).tree.children sign t.band t.prefixValues →
      ∀ h : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
        closure R.ordinary.larger ⊆
          ((K.backgroundAtlas l).coefficient sign
            ((PacketLabel.child t.band t.prefixValues a).terminalExponent h)).domain) :
    BackgroundRoomFits K R R' := by
  classical
  intro l sign α h new
  rcases new with ⟨t, ht, fresh, a, ha, j, hc, rfl⟩ | ⟨u, hu, fresh, hl, hs, rfl⟩ |
      ⟨t, ht, fresh, hs, a, ha, hc, rfl⟩ | ⟨t, ht, active, a, ha, hc, rfl⟩
  · have hj : j.val + 1 = m := congrArg Fin.val h
    refine fit.2.2 _ (Or.inl ⟨t, by rw [transitions]; exact ht, fresh, htr t _ ?_⟩)
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_flatMap.mpr ⟨sign, ?_,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
    · cases sign <;> simp
    · rw [dif_pos hj]
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨hc, ha⟩), rfl⟩
  · subst hs
    refine fit.2.2 _ (Or.inr (Or.inr ⟨u, by rw [uses]; exact hu, fresh, hus u _ ?_⟩))
    refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩
    rw [dif_pos ⟨hl, h⟩]
    exact List.mem_singleton_self _
  · subst hs
    have hj : t.band.val + 1 = m := congrArg Fin.val h
    refine fit.2.2 _ (Or.inl ⟨t, by rw [transitions]; exact ht, fresh, htr t _ ?_⟩)
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
    rw [dif_pos hj]
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨hc, ha⟩), rfl⟩

  · by_cases old : t ∈ R.transitions
    · exact activated t old l sign ht active a ha hc h
    · have side := active.1
      subst sign
      have hj : t.band.val + 1 = m := congrArg Fin.val h
      refine fit.2.2 _ (Or.inl ⟨t, by rw [transitions]; exact ht, old, htr t _ ?_⟩)
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
      rw [dif_pos hj]
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨hc, ha⟩), rfl⟩

#print axioms backgroundRoomFits_of_fits

end Hilbert16.CleanRoom.Series

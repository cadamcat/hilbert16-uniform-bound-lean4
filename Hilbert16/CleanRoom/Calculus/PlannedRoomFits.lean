import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
/-! # Rooms which fit the plans of a chart dispersal

A room fits a request from the request without items exactly when its closure lies in finitely many neighbourhoods of the
ordinary point: the coefficient domains of the terminal labels the request may use (its label pairs, the labels of its
domain uses, the window children of its transitions) and the domains the core lists for its items. Every room has a
smaller one whose closure lies in finitely many given neighbourhoods. A room fits a later request from the request
without items when it fits the earlier one so and fits the later one from the earlier one on that room.
The background coefficients of a chart dispersal live on the domain of its chart extension. The plan of a chart
dispersal, planned again on a smaller room whose closure lies in the domains its plan may use, in the named
neighbourhoods and in the domain of the chart extension, keeps that room, which fits it from the request without items.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:34–77,101–158`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)

section Domains

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The domains in whose closure a room must lie to fit a request from the request without items: the coefficient
domains of the terminal labels the request may use, and the domains the core lists for its items. -/
def FitDomain (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (U : Set (ComplexSpace n)) : Prop :=
  (∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
      ((sign, α) ∈ R.labels ∨ (∃ u ∈ R.domainUses, u.sign = sign ∧ u.label = α) ∨
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = sign ∧ a ∈ K.tree.children sign t.band t.prefixValues ∧
              α = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (K.backgroundAtlas l).tree.children sign j 0 ∧
              α = PacketLabel.child j 0 a)) ∧
      U = (K.coefficient sign (α.terminalExponent hα)).domain) ∨
    (∃ t ∈ R.transitions, U ∈ K.transitionDomains t) ∨ (∃ x ∈ R.labels, U ∈ K.labelDomains x) ∨
    ∃ u ∈ R.domainUses, U ∈ K.useDomains u

/-- A room whose closure lies in every domain a request may use fits the request from the request without items. -/
theorem ordinaryRoomFits_empty {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {O : OrdinaryRoom n b}
    (h : ∀ U, FitDomain K R U → closure O.larger ⊆ U) :
    OrdinaryRoomFits K (PacketRequest.empty O) { R with ordinaryDomainRequirements := [] } := by
  refine ⟨fun sign α hα new => h _ (Or.inl ⟨sign, α, hα, ?_, rfl⟩), fun U listed _ => ?_, fun U new => h U (Or.inr ?_)⟩
  · rcases new with ⟨here, -⟩ | ⟨u, hu, -, hs, hl⟩ | ⟨t, ht, -, a, ha, hw⟩
    · exact Or.inl here
    · exact Or.inr (Or.inl ⟨u, hu, hs, hl⟩)
    · exact Or.inr (Or.inr ⟨t, ht, a, ha, hw⟩)
  · exact absurd listed (List.not_mem_nil)
  · rcases new with ⟨t, ht, -, hU⟩ | ⟨x, hx, -, hU⟩ | ⟨u, hu, -, hU⟩
    · exact Or.inl ⟨t, ht, hU⟩
    · exact Or.inr (Or.inl ⟨x, hx, hU⟩)
    · exact Or.inr (Or.inr ⟨u, hu, hU⟩)

/-- A request fits itself: it adds nothing. -/
theorem ordinaryRoomFits_self (K : PacketCore Tag F n b) (R : PacketRequest m n k b) : OrdinaryRoomFits K R R := by
  refine ⟨fun sign α hα new => ?_, fun U here old => (old here).elim, fun U new => ?_⟩
  · rcases new with ⟨here, old⟩ | ⟨u, hu, old, -⟩ | ⟨t, ht, old, -⟩
    · exact (old here).elim
    · exact (old hu).elim
    · exact (old ht).elim
  · rcases new with ⟨t, ht, old, -⟩ | ⟨x, hx, old, -⟩ | ⟨u, hu, old, -⟩
    · exact (old ht).elim
    · exact (old hx).elim
    · exact (old hu).elim

/-- A request may use finitely many domains. -/
theorem fitDomain_finite (K : PacketCore Tag F n b) (R : PacketRequest m n k b) : {U | FitDomain K R U}.Finite := by
  classical
  have hlab : (⋃ x ∈ (R.labels : Set (Bool × PacketLabel m)),
      {U : Set (ComplexSpace n) | ∃ h : x.2.1 = Fin.last m,
        U = (K.coefficient x.1 (x.2.terminalExponent h)).domain}).Finite :=
    R.labels.finite_toSet.biUnion fun x _ => Set.Subsingleton.finite (by
      rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩; rfl)
  have huse : (⋃ u ∈ {u | u ∈ R.domainUses},
      {U : Set (ComplexSpace n) | ∃ h : u.label.1 = Fin.last m,
        U = (K.coefficient u.sign (u.label.terminalExponent h)).domain}).Finite :=
    R.domainUses.finite_toSet.biUnion fun u _ => Set.Subsingleton.finite (by
      rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩; rfl)
  have htr : (⋃ t ∈ {t | t ∈ R.transitions},
      {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
        (a : ℝ), a < max 0 t.budget + 1 ∧
        ((t.sign = sign ∧ a ∈ K.tree.children sign t.band t.prefixValues ∧
            α = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m, a ∈ (K.backgroundAtlas l).tree.children sign j 0 ∧
            α = PacketLabel.child j 0 a) ∧
        U = (K.coefficient sign (α.terminalExponent hα)).domain}).Finite :=
    R.transitions.finite_toSet.biUnion fun t _ => PacketRequest.transitionWindowDomains_finite K t
  have hlt : (⋃ t ∈ {t | t ∈ R.transitions}, {U | U ∈ K.transitionDomains t}).Finite :=
    R.transitions.finite_toSet.biUnion fun t _ => (K.transitionDomains t).finite_toSet
  have hll : (⋃ x ∈ (R.labels : Set (Bool × PacketLabel m)), {U | U ∈ K.labelDomains x}).Finite :=
    R.labels.finite_toSet.biUnion fun x _ => (K.labelDomains x).finite_toSet
  have hlu : (⋃ u ∈ {u | u ∈ R.domainUses}, {U | U ∈ K.useDomains u}).Finite :=
    R.domainUses.finite_toSet.biUnion fun u _ => (K.useDomains u).finite_toSet
  refine ((((hlab.union huse).union htr).union hlt).union (hll.union hlu)).subset ?_
  rintro U (⟨sign, α, hα, used, rfl⟩ | ⟨t, ht, hU⟩ | ⟨x, hx, hU⟩ | ⟨u, hu, hU⟩)
  · rcases used with hx | ⟨u, hu, hus, hul⟩ | ⟨t, ht, a, ha, hw⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := (sign, α)) hx ⟨hα, rfl⟩))))
    · subst hus hul
      exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := u) hu ⟨hα, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := t) ht ⟨sign, α, hα, a, ha, hw, rfl⟩)))
  · exact Or.inl (Or.inr (Set.mem_biUnion (x := t) ht hU))
  · exact Or.inr (Or.inl (Set.mem_biUnion (x := x) hx hU))
  · exact Or.inr (Or.inr (Set.mem_biUnion (x := u) hu hU))

/-- Every domain a request may use is a neighbourhood of the ordinary point. -/
theorem fitDomain_nhds {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (hU : FitDomain K R U) : U ∈ nhds (complexify b) := by
  rcases hU with ⟨sign, α, hα, -, rfl⟩ | ⟨t, -, hU⟩ | ⟨x, -, hU⟩ | ⟨u, -, hU⟩
  · exact (K.coefficient sign _).domain_open.mem_nhds (K.coefficient sign _).contains_germ
  · exact K.transitionDomains_nhds t U hU
  · exact K.labelDomains_nhds x U hU
  · exact K.useDomains_nhds u U hU

/-- Inside every room there is a room whose closure lies in finitely many given neighbourhoods of the ordinary point and
in every domain a request may use. -/
theorem exists_fitRoom (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (extra : Set (Set (ComplexSpace n))) (finite : extra.Finite) (near : ∀ U ∈ extra, U ∈ nhds (complexify b)) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ room.smaller ∧ small.larger ⊆ room.larger ∧
      (∀ U ∈ extra, closure small.larger ⊆ U) ∧ ∀ U, FitDomain K R U → closure small.larger ⊆ U := by
  classical
  have all : (extra ∪ {U | FitDomain K R U}).Finite := finite.union (fitDomain_finite K R)
  obtain ⟨small, smaller, larger, inside⟩ :=
    exists_roomInRequirements ({ R with ordinaryDomainRequirements := all.toFinset.toList } : PacketRequest m n k b) room
  have listed {U : Set (ComplexSpace n)} (h : U ∈ extra ∪ {U | FitDomain K R U}) : closure small.larger ⊆ U := by
    refine inside U ?_ ?_
    · change U ∈ all.toFinset.toList
      rw [Finset.mem_toList, Set.Finite.mem_toFinset]
      exact h
    · rcases h with h | h
      · exact near U h
      · exact fitDomain_nhds h
  exact ⟨small, smaller, larger, fun U h => listed (Or.inl h), fun U h => listed (Or.inr h)⟩

end Domains

section Dispersal

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k}
  {b : Space n} {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {array : PairedArray m n b} {E : FlagChartExtension C}

end Dispersal

end Hilbert16.CleanRoom.JointGrowth

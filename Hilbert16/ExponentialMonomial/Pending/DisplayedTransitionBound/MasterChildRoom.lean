import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CommonTransitionRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RemainderExpansionJets
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Overlap, smoothness, and combination lemmas for common Taylor valuations
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem CurrentRoom.logarithm_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (R1 R2 : CurrentRoom C sign band) (hlift : R1.lift = R2.lift)
    (l : Fin m) {x : ComplexSpace (n + k)} (hx : x ∈ R1.domain ∩ R2.domain) :
    (C.logarithm sign band l).value (R1.logarithm l) x =
      (C.logarithm sign band l).value (R2.logarithm l) x :=
  (C.logarithm sign band l).overlap (R1.logarithm l) (R2.logarithm l)
    ((R1.logarithm_lift l).trans (hlift.trans (R2.logarithm_lift l).symm))
    ⟨((R1.mem_domain x).mp hx.1).1 l, ((R2.mem_domain x).mp hx.2).1 l⟩

theorem CurrentRoom.background_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (R1 R2 : CurrentRoom C sign band) (hlift : R1.lift = R2.lift)
    (l : Fin m) {x : ComplexSpace (n + k)} (hx : x ∈ R1.domain ∩ R2.domain) :
    (C.background sign band l).value (R1.background l) x =
      (C.background sign band l).value (R2.background l) x :=
  (C.background sign band l).overlap (R1.background l) (R2.background l)
    ((R1.background_lift l).trans (hlift.trans (R2.background_lift l).symm))
    ⟨((R1.mem_domain x).mp hx.1).2 l, ((R2.mem_domain x).mp hx.2).2 l⟩

theorem CurrentRoom.scaleValue_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (R1 R2 : CurrentRoom C sign band) (hlift : R1.lift = R2.lift)
    (l : Fin m) {x : ComplexSpace (n + k)} (hx : x ∈ R1.domain ∩ R2.domain) :
    R1.scaleValue l x = R2.scaleValue l x := by
  simp only [CurrentRoom.scaleValue, CurrentRoom.logarithm_overlap R1 R2 hlift l hx]

theorem TaylorRoom.valuation_background_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift) (l : Fin m)
    {x : ComplexSpace (n + k)} (hx : x ∈ S1.domain ∩ S2.domain) :
    (S1.valuation x).background l = (S2.valuation x).background l :=
  CurrentRoom.background_overlap S1.room S2.room hlift l
    ⟨((S1.mem_domain x).mp hx.1).1, ((S2.mem_domain x).mp hx.2).1⟩

theorem TaylorRoom.valuation_scale_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift) (l : Fin m)
    {x : ComplexSpace (n + k)} (hx : x ∈ S1.domain ∩ S2.domain) :
    (S1.valuation x).scale l = (S2.valuation x).scale l :=
  CurrentRoom.scaleValue_overlap S1.room S2.room hlift l
    ⟨((S1.mem_domain x).mp hx.1).1, ((S2.mem_domain x).mp hx.2).1⟩

theorem TaylorRoom.valuation_factor_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift)
    {f : Fin m × Space band.val} (hf1 : f ∈ termFactors terms1) (hf2 : f ∈ termFactors terms2)
    {x : ComplexSpace (n + k)} (hx : x ∈ S1.domain ∩ S2.domain) :
    (S1.valuation x).factor f = (S2.valuation x).factor f := by
  simp only [TaylorRoom.valuation, dite_eq_left hf1, dite_eq_left hf2, TaylorRoom.factorValue]
  exact ((C.backgroundAtlas f.1).raw sign ⟨band.castSucc, f.2⟩).overlap
    (S1.factor ⟨f, hf1⟩) (S2.factor ⟨f, hf2⟩)
    ((S1.factor_lift ⟨f, hf1⟩).trans (hlift.trans (S2.factor_lift ⟨f, hf2⟩).symm))
    ⟨((S1.mem_domain x).mp hx.1).2 ⟨f, hf1⟩, ((S2.mem_domain x).mp hx.2).2 ⟨f, hf2⟩⟩

theorem TaylorRoom.term_value_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift)
    {τ : TaylorTerm m band.val}
    (h1 : ∀ f ∈ τ.factors, f ∈ termFactors terms1)
    (h2 : ∀ f ∈ τ.factors, f ∈ termFactors terms2)
    {x : ComplexSpace (n + k)} (hx : x ∈ S1.domain ∩ S2.domain) :
    τ.value (S1.valuation x) = τ.value (S2.valuation x) := by
  have hmap : τ.factors.map (S1.valuation x).factor =
      τ.factors.map (S2.valuation x).factor :=
    List.map_congr_left fun f hf =>
      TaylorRoom.valuation_factor_overlap S1 S2 hlift (h1 f hf) (h2 f hf) hx
  have hbg : ∀ l, (S1.valuation x).background l = (S2.valuation x).background l :=
    fun l => TaylorRoom.valuation_background_overlap S1 S2 hlift l hx
  have hscale : ∀ l, (S1.valuation x).scale l = (S2.valuation x).scale l :=
    fun l => TaylorRoom.valuation_scale_overlap S1 S2 hlift l hx
  simp only [TaylorTerm.value, hmap, hbg, hscale]

theorem TaylorRoom.series_value_overlap
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift)
    {p : TaylorSeries m band.val}
    (h1 : TaylorSeries.FactorsWithin (termFactors terms1) p)
    (h2 : TaylorSeries.FactorsWithin (termFactors terms2) p)
    {Z1 Z2 : ℂ} (hZ : Z1 = Z2)
    {x : ComplexSpace (n + k)} (hx : x ∈ S1.domain ∩ S2.domain) :
    TaylorSeries.value (S1.valuation x) Z1 p = TaylorSeries.value (S2.valuation x) Z2 p := by
  subst hZ
  unfold TaylorSeries.value
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  rw [TaylorRoom.term_value_overlap S1 S2 hlift (h1 q hq) (h2 q hq) hx]

theorem TaylorRoom.term_value_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (τ : TaylorTerm m band.val)
    (hτ : ∀ f ∈ τ.factors, f ∈ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => τ.value (S.valuation x)) S.domain := by
  have hsub : termFactors [τ] ⊆ termFactors terms := by
    intro f hf
    simp only [termFactors, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_toFinset] at hf
    exact hτ f hf
  have h := TaylorRoom.subterms_smooth S [τ] hsub
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h

theorem TaylorRoom.series_term_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (R_cur : CurrentRoom C sign j) (S : TaylorRoom C sign band terms)
    (p : ℝ × TaylorTerm m band.val)
    (hp : ∀ f ∈ p.2.factors, f ∈ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.weight (R_cur.scaleValue j x) p.1 * p.2.value (S.valuation x))
      (R_cur.domain ∩ S.domain) := by
  have hw : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.weight (R_cur.scaleValue j x) p.1)
      (R_cur.domain ∩ S.domain) := by
    unfold TaylorSeries.weight
    exact ContDiffOn.cexp (contDiffOn_const.mul ((R_cur.scale_smooth j).mono inter_subset_left))
  exact hw.mul ((TaylorRoom.term_value_smooth S p.2 hp).mono inter_subset_right)

theorem TaylorRoom.series_value_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (R_cur : CurrentRoom C sign j) (S : TaylorRoom C sign band terms)
    (L : TaylorSeries m band.val)
    (hL : TaylorSeries.FactorsWithin (termFactors terms) L) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.value (S.valuation x) (R_cur.scaleValue j x) L)
      (R_cur.domain ∩ S.domain) := by
  induction L with
  | nil =>
      simpa [TaylorSeries.value] using
        (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace (n + k) => (0 : ℂ)) _)
  | cons p L ih =>
      have hhead := TaylorRoom.series_term_smooth R_cur S p (hL p List.mem_cons_self)
      have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      simpa [TaylorSeries.value, List.map_cons, List.sum_cons] using hhead.add htail

theorem termFactors_append_left {d : ℕ} (terms1 terms2 : List (TaylorTerm m d)) :
    termFactors terms1 ⊆ termFactors (terms1 ++ terms2) := by
  intro f hf
  simp only [termFactors, List.flatMap_append, List.toFinset_append, Finset.mem_union] at hf ⊢
  exact Or.inl hf

theorem termFactors_append_right {d : ℕ} (terms1 terms2 : List (TaylorTerm m d)) :
    termFactors terms2 ⊆ termFactors (terms1 ++ terms2) := by
  intro f hf
  simp only [termFactors, List.flatMap_append, List.toFinset_append, Finset.mem_union] at hf ⊢
  exact Or.inr hf

theorem mem_termFactors_append {d : ℕ} {terms1 terms2 : List (TaylorTerm m d)}
    {f : Fin m × Space d} (hf : f ∈ termFactors (terms1 ++ terms2)) :
    f ∈ termFactors terms1 ∨ f ∈ termFactors terms2 := by
  simp only [termFactors, List.flatMap_append, List.toFinset_append, Finset.mem_union] at hf
  exact hf

/-- Combine two `TaylorRoom`s with equal `.room.lift` into a single `TaylorRoom`
for the concatenated term list `terms1 ++ terms2`. -/
def TaylorRoom.append
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift) :
    TaylorRoom C sign band (terms1 ++ terms2) where
  room := S1.room
  factor := fun f =>
    if h1 : f.1 ∈ termFactors terms1 then
      S1.factor ⟨f.1, h1⟩
    else
      S2.factor ⟨f.1, (mem_termFactors_append f.2).resolve_left h1⟩
  factor_lift := fun f => by
    by_cases h1 : f.1 ∈ termFactors terms1
    · rw [dite_eq_left h1]
      exact S1.factor_lift ⟨f.1, h1⟩
    · rw [dite_eq_right h1]
      exact (S2.factor_lift ⟨f.1, (mem_termFactors_append f.2).resolve_left h1⟩).trans hlift.symm

@[simp] theorem TaylorRoom.append_room
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift) :
    (S1.append S2 hlift).room = S1.room := rfl

theorem TaylorRoom.mem_append_domain
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms1 terms2 : List (TaylorTerm m band.val)}
    (S1 : TaylorRoom C sign band terms1) (S2 : TaylorRoom C sign band terms2)
    (hlift : S1.room.lift = S2.room.lift)
    {x : ComplexSpace (n + k)} (hx1 : x ∈ S1.domain) (hx2 : x ∈ S2.domain) :
    x ∈ (S1.append S2 hlift).domain := by
  have h1 := (S1.mem_domain x).mp hx1
  have h2 := (S2.mem_domain x).mp hx2
  refine (TaylorRoom.mem_domain (S1.append S2 hlift) x).mpr ⟨h1.1, fun f => ?_⟩
  simp only [TaylorRoom.append]
  by_cases hf1 : f.1 ∈ termFactors terms1
  · rw [dite_eq_left hf1]
    exact h1.2 ⟨f.1, hf1⟩
  · rw [dite_eq_right hf1]
    exact h2.2 ⟨f.1, (mem_termFactors_append f.2).resolve_left hf1⟩

theorem exists_combined_taylorRoom
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {α : Type*} (xs : List α) (termsOf : α → List (TaylorTerm m band.val))
    {terms0 : List (TaylorTerm m band.val)}
    (S0 : TaylorRoom C sign band terms0)
    {x : ComplexSpace (n + k)} (hx0 : x ∈ S0.domain)
    {L : Tag} (hL0 : S0.room.lift = L)
    (hxs : ∀ a ∈ xs, ∃ Sa : TaylorRoom C sign band (termsOf a),
      x ∈ Sa.domain ∧ Sa.room.lift = L) :
    ∃ S : TaylorRoom C sign band (xs.foldr (fun a acc => termsOf a ++ acc) terms0),
      x ∈ S.domain ∧ S.room.lift = L ∧
      termFactors terms0 ⊆
        termFactors (xs.foldr (fun a acc => termsOf a ++ acc) terms0) ∧
      ∀ a ∈ xs, termFactors (termsOf a) ⊆
        termFactors (xs.foldr (fun a acc => termsOf a ++ acc) terms0) := by
  induction xs with
  | nil =>
      exact ⟨S0, hx0, hL0, Finset.Subset.rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a xs ih =>
      obtain ⟨Sa, hxa, hLa⟩ := hxs a List.mem_cons_self
      obtain ⟨Stail, hxtail, hLtail, hsub0, hsub_xs⟩ :=
        ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))
      have hlift : Sa.room.lift = Stail.room.lift := hLa.trans hLtail.symm
      refine ⟨Sa.append Stail hlift,
        Sa.mem_append_domain Stail hlift hxa hxtail, hLa, ?_, ?_⟩
      · exact hsub0.trans (termFactors_append_right (termsOf a) _)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact termFactors_append_left (termsOf b) _
        · exact (hsub_xs b hb').trans (termFactors_append_right (termsOf a) _)

end Hilbert16.ExponentialMonomial

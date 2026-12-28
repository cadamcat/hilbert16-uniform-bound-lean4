import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Evaluation of a background tail

Source: 03-separation.tex:106–109; 04-calculus.tex:93–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical

private theorem complexIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons _slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ))) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

private def transportLifted {d : ℕ} {g g' : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (hg : g' = g) (hD : D' = D)
    (ev : LiftedEvaluation g D input) : LiftedEvaluation g' D' input where
  lift := ev.lift
  jet := ev.jet
  locally_represented := by
    subst hg
    subst hD
    exact ev.locally_represented

private def zeroLiftedEvaluation {d : ℕ} (g : LiftedFunction Tag d)
    (input : ℂ → ComplexSpace d) (hzero : ∀ r x, g.value r x = 0)
    (hcover : ∀ t : Tag, ∃ r : g.Representative, g.tag r = t ∧ g.domain r = Set.univ)
    (t : Tag) : LiftedEvaluation g Set.univ input where
  lift := t
  jet := fun _ _ => 0
  locally_represented := by
    intro z _
    rcases hcover t with ⟨r, htag, hdom⟩
    refine ⟨Set.univ, r, isOpen_univ, Set.mem_univ z, htag, ?_⟩
    intro w _
    refine ⟨?_, ?_⟩
    · rw [hdom]
      exact Set.mem_univ (input w)
    · intro word
      rw [show g.value r = fun _ => (0 : ℂ) from funext fun x => hzero r x]
      exact (congrFun (complexIndependentJet_zero word) (input w)).symm

private def backgroundTailTag {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (_p : Fin m) (sign : Bool)
    (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

private def backgroundTailDomain {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (l p : Fin m) (π : Space p.val)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if UnderPrefix p π α then E.backgroundRawDomain l sign α else Set.univ

private theorem backgroundTailDomain_prefix {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (l p : Fin m) (π : Space p.val) (sign : Bool) (α : PacketLabel m)
    (h : UnderPrefix p π α) :
    backgroundTailDomain E l p π sign α = E.backgroundRawDomain l sign α := by
  unfold backgroundTailDomain
  rw [ite_eq_left h]

private theorem backgroundTailDomain_outside {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (l p : Fin m) (π : Space p.val) (sign : Bool) (α : PacketLabel m)
    (h : ¬ UnderPrefix p π α) :
    backgroundTailDomain E l p π sign α = Set.univ := by
  unfold backgroundTailDomain
  rw [ite_eq_right h]

private def backgroundTailRaw (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((restrictedAtlas C l p π).raw sign α)
      (backgroundTailDomain E l p π sign α) T.input :=
  if h : UnderPrefix p π α then
    transportLifted ((restrictedAtlas_spec C l p π).1 sign α h)
      (backgroundTailDomain_prefix E l p π sign α h) (E.backgroundRaw l sign α)
  else
    transportLifted rfl (backgroundTailDomain_outside E l p π sign α h)
      (zeroLiftedEvaluation ((restrictedAtlas C l p π).raw sign α) T.input
        ((restrictedAtlas_spec C l p π).2.1 sign α h).2
        ((restrictedAtlas_spec C l p π).2.1 sign α h).1
        (backgroundTailTag E p sign α))

private theorem labelBackgroundUse_node {l : Fin m} {x : Bool × PacketLabel m}
    {u : PacketDomainUse m} (h : labelBackgroundUse l x = some u) :
    u.backgroundNode = some l := by
  unfold labelBackgroundUse at h
  by_cases hlt : x.2.1.val < m
  · rw [dite_eq_left hlt] at h
    cases h
    rfl
  · rw [dite_eq_right hlt] at h
    cases h

private theorem backgroundDemand_domainUse_none {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ (backgroundDemand l p π R).domainUses) (hnone : u.backgroundNode = none) :
    u ∈ R.domainUses := by
  simp only [mem_backgroundDemand_uses, backgroundGeneratedUses, List.mem_append,
    List.mem_filterMap, List.mem_map, or_assoc] at hu
  rcases hu with hu | ⟨_x, -, hx⟩ | ⟨_v, -, hv⟩ | ⟨_t, -, ht⟩
  · exact hu
  · have hnode := labelBackgroundUse_node hx
    rw [hnone] at hnode
    cases hnode
  · rw [← hv] at hnone
    simp [PacketDomainUse.toBackground] at hnone
  · rw [← ht] at hnone
    simp [transitionBackgroundUse] at hnone

/-- The coefficient cut of 04-calculus.tex:245–313,407–429 includes a terminal
key whether requested directly or by a main use of the finite list. -/
theorem backgroundDemand_terminal_mem {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (used : (backgroundDemand l p π R).RequestedMainLabel sign α) (ht : α.1.val = m) :
    (sign, α) ∈ backgroundCutLabels p π R := by
  rcases used with h | ⟨u, hu, hb, rfl, rfl, _⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (mem_backgroundTerminalKeys.mpr
      ⟨u, backgroundDemand_domainUse_none hu hb, hb, ht, rfl⟩)

private theorem backgroundDemand_toBackground_mem (l p : Fin m) (π : Space p.val)
    {R : PacketRequest m n k b} {u : PacketDomainUse m} (hu : u ∈ R.domainUses)
    (hnone : u.backgroundNode = none) :
    PacketDomainUse.toBackground l u ∈ (backgroundDemand l p π R).domainUses := by
  have hfilter : u ∈ R.domainUses.filter (fun v => decide (v.backgroundNode = none)) := by
    rw [List.mem_filter]
    exact ⟨hu, decide_eq_true hnone⟩
  have hmap : PacketDomainUse.toBackground l u ∈
      (R.domainUses.filter (fun v => decide (v.backgroundNode = none))).map
        (PacketDomainUse.toBackground l) :=
    List.mem_map.mpr ⟨u, hfilter, rfl⟩
  exact (mem_backgroundDemand_uses l p π R _).mpr
    (Or.inr (List.mem_append_left _ (List.mem_append_right _ hmap)))

private theorem backgroundDemand_labelUse_mem (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (sign, ⟨j.castSucc, α⟩) ∈ (backgroundDemand l p π R).labels) :
    (⟨sign, ⟨j.castSucc, α⟩, some l, j, .band⟩ : PacketDomainUse m) ∈
      (backgroundDemand l p π R).domainUses := by
  have hfin : (sign, ⟨j.castSucc, α⟩) ∈ (tailRequested p π R).labels := hlab
  have hlt : ((⟨j.castSucc, α⟩ : PacketLabel m).1 : ℕ) < m := j.isLt
  have hsome : ∃ owner : Fin m,
      labelBackgroundUse l (sign, ⟨j.castSucc, α⟩) =
        some ⟨sign, ⟨j.castSucc, α⟩, some l, owner, .band⟩ ∧ owner = j := by
    unfold labelBackgroundUse
    rw [dite_eq_left hlt]
    exact ⟨_, rfl, Fin.ext rfl⟩
  rcases hsome with ⟨_owner, hsome, howner⟩
  have hfm : (⟨sign, ⟨j.castSucc, α⟩, some l, j, .band⟩ : PacketDomainUse m) ∈
      ((R.labels ∪ {(true, ⟨p.castSucc, π⟩), (false, ⟨p.castSucc, π⟩)}).toList.filterMap
        (labelBackgroundUse l)) := by
    rw [List.mem_filterMap]
    refine ⟨(sign, ⟨j.castSucc, α⟩), Finset.mem_toList.mpr hfin, ?_⟩
    cases howner
    exact hsome
  exact (mem_backgroundDemand_uses l p π R _).mpr
    (Or.inr (List.mem_append_left _ (List.mem_append_left _ hfm)))

private theorem backgroundTailRaw_lift_prefix (C : PacketCore Tag F n b) (l p : Fin m)
    (π : Space p.val) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : UnderPrefix p π ⟨j.castSucc, α⟩) :
    (backgroundTailRaw C l p π E sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
  unfold backgroundTailRaw
  rw [dite_eq_left h]
  exact E.backgroundRaw_lift l sign j α

private theorem backgroundTailRaw_lift_outside (C : PacketCore Tag F n b) (l p : Fin m)
    (π : Space p.val) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : ¬ UnderPrefix p π ⟨j.castSucc, α⟩) :
    (backgroundTailRaw C l p π E sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
  unfold backgroundTailRaw
  rw [dite_eq_right h]
  unfold backgroundTailTag
  have hlt : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m := j.isLt
  rw [dite_eq_left hlt]
  exact congr_arg (E.lift sign) (Fin.ext rfl)

private theorem backgroundTailRaw_jet_prefix (C : PacketCore Tag F n b) (l p : Fin m)
    (π : Space p.val) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m)
    (h : UnderPrefix p π α) :
    (backgroundTailRaw C l p π E sign α).jet = (E.backgroundRaw l sign α).jet := by
  unfold backgroundTailRaw
  rw [dite_eq_left h]
  rfl

private theorem backgroundTailRaw_jet_outside (C : PacketCore Tag F n b) (l p : Fin m)
    (π : Space p.val) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m)
    (h : ¬ UnderPrefix p π α) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (backgroundTailRaw C l p π E sign α).jet word z = 0 := by
  unfold backgroundTailRaw
  rw [dite_eq_right h]
  rfl

private theorem backgroundTailRaw_terminal_lift (C : PacketCore Tag F n b) (l p : Fin m)
    (π : Space p.val) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    (backgroundTailRaw C l p π E sign (PacketLabel.leaf m ν)).lift = E.terminalLift sign := by
  by_cases hpre : UnderPrefix p π (PacketLabel.leaf m ν)
  · unfold backgroundTailRaw
    rw [dite_eq_left hpre]
    exact E.backgroundRaw_terminal_lift l sign ν
  · unfold backgroundTailRaw
    rw [dite_eq_right hpre]
    unfold backgroundTailTag
    have hleaf : ¬ (PacketLabel.leaf m ν).1.val < m := by
      have hval : (PacketLabel.leaf m ν).1.val = m := rfl
      rw [hval]
      exact lt_irrefl m
    rw [dite_eq_right hleaf]
    rfl

/-- The selected background request includes the occurrence of
each listed main label and each owned use, at the same owner.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem backgroundDemand_requested (l p : Fin m) (π : Space p.val)
    {R : PacketRequest m n k b} {sign : Bool} {j : Fin m} {α : Space j.val}
    (used : (backgroundDemand l p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    RequestedBackgroundLabel (backgroundDemand l p π R) sign j α l := by
  rcases used with hl | ⟨u, hu, hb, hs, he, ho⟩
  · exact ⟨_, backgroundDemand_labelUse_mem l p π R sign j α hl, rfl, rfl, rfl, Or.inl rfl⟩
  · have hm := backgroundDemand_toBackground_mem l p π
      (backgroundDemand_domainUse_none hu hb) hb
    exact ⟨_, hm, hs, rfl, he, ho⟩

/-- At each active use, preserve the original sign, label, owner and
region when passing to its background raw.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem backgroundDemand_occurrence (l p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b} {T : PacketTest F n b W} {sign : Bool}
    {α : PacketLabel m} {z : ℂ}
    (used : T.MainDemandAt (backgroundDemand l p π R) sign α z) :
    T.BackgroundDemandAt (backgroundDemand l p π R) l sign α z := by
  rcases used with ⟨j, v, rfl, hl, hz⟩ | ⟨u, hu, hb, hs, he, ho, hz⟩
  · exact ⟨_, backgroundDemand_labelUse_mem l p π R sign j v hl, rfl, rfl, rfl, Or.inl rfl, hz⟩
  · have hm := backgroundDemand_toBackground_mem l p π
      (backgroundDemand_domainUse_none hu hb) hb
    exact ⟨_, hm, hs, rfl, he, ho, hz⟩

/-- A smaller growth request contributes its actual labels and uses to
the same background demand, without changing their regions.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,288–304. -/
theorem backgroundDemand_main (l p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b} {T : PacketTest F n b W} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (used : T.MainDemandAt R sign α z) :
    T.MainDemandAt (backgroundDemand l p π R) sign α z := by
  rcases used with ⟨j, v, he, hl, hz⟩ | ⟨u, hu, rest⟩
  · exact Or.inl ⟨j, v, he, Finset.mem_union_left _ hl, hz⟩
  · exact Or.inr ⟨u, List.mem_append_left _ hu, rest⟩

/- Proof sketch. Under the prefix take the domain `E.backgroundRawDomain l sign α`
and the evaluation `E.backgroundRaw l sign α` transported along the first part of
`restrictedAtlas_spec` (jets and lift unchanged); elsewhere domain `Set.univ` and the
constant zero evaluation from the zero representatives of the second part (lift
`E.lift sign j` at band labels, `E.terminalLift sign` at leaves). `lift`:
`E.backgroundRaw_lift`. `terminal_lift`: `E.backgroundRaw_terminal_lift` under the
prefix, and the zero raw's leaf tag outside. `requested`: a
demanded band label under the prefix has the band use `labelBackgroundUse` in the
demand, hence in `W` (`hW`), and `E.requested_domains` (its `some l` branch) gives
the room. `domain_uses`: a demanded packet use `u` has `u.toBackground l` in the
demand; `E.requested_domains` covers its region by the background raw domain. -/
/-- Along every test of a request refining the demand, the restricted background
atlas is evaluated by the packet's background raw evaluations under the prefix (with
their lifts) and by zero elsewhere. Source: 04-calculus.tex:93–109,141–158. -/
theorem backgroundEvaluation_exists (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    ∃ L : TailEvalOn (backgroundDemand l p π R) (restrictedAtlas C l p π) E,
      (∀ sign α, UnderPrefix p π α → L.domain sign α = E.backgroundRawDomain l sign α ∧
        ∀ word, (L.raw sign α).jet word = (E.backgroundRaw l sign α).jet word) ∧
      (∀ sign α, ¬ UnderPrefix p π α → ∀ word z, (L.raw sign α).jet word z = 0) ∧
      (∀ sign α, UnderPrefix p π α → (L.raw sign α).lift = (E.backgroundRaw l sign α).lift) ∧
      ∀ sign α, ¬ UnderPrefix p π α → L.domain sign α = Set.univ := by
  have hb : (backgroundDemand l p π R).backstep ≤ W.backstep :=
    hW.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨{
    room := T.tailRoom_of_backstep hb
    coverageThreshold := E.coverageThreshold
    coverage_ready := E.coverage_ready
    domain := backgroundTailDomain E l p π
    domain_open := fun sign α => by
      unfold backgroundTailDomain
      split_ifs
      · exact E.backgroundRawDomain_open l sign α
      · exact isOpen_univ
    terminal_lift := fun sign ν => backgroundTailRaw_terminal_lift C l p π E sign ν
    raw := fun sign α => backgroundTailRaw C l p π E sign α
    lift := ?_
    requested := ?_
    domain_uses := ?_
  }, ?_, ?_, ?_, fun sign α hpre => backgroundTailDomain_outside E l p π sign α hpre⟩
  · intro sign j α
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · exact backgroundTailRaw_lift_prefix C l p π E sign j α hpre
    · exact backgroundTailRaw_lift_outside C l p π E sign j α hpre
  · intro sign j α hlab z hz
    have huse := backgroundDemand_labelUse_mem l p π R sign j α hlab
    have hsub : T.admittedRegion E.coverageThreshold sign j .band ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ :=
      E.requested_domains _ (hW.2.2.2.1 _ huse) (Or.inl rfl)
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · rw [backgroundTailDomain_prefix E l p π sign ⟨j.castSucc, α⟩ hpre]
      exact hsub ⟨T.ownerRegion_onTail_subset (T.tailRoom_of_backstep hb) _ _ _ hz.1,
        (sub_le_sub_left hb T.workingAnchor).trans hz.2.1, hz.2.2⟩
    · rw [backgroundTailDomain_outside E l p π sign ⟨j.castSucc, α⟩ hpre]
      exact Set.mem_univ z
  · intro u hu hnone hguard
    have hub := backgroundDemand_toBackground_mem l p π
      (backgroundDemand_domainUse_none hu hnone) hnone
    have hsub := E.requested_domains (PacketDomainUse.toBackground l u) (hW.2.2.2.1 _ hub) hguard
    intro z hz
    by_cases hpre : UnderPrefix p π u.label
    · rw [backgroundTailDomain_prefix E l p π u.sign u.label hpre]
      exact hsub ⟨T.ownerRegion_onTail_subset (T.tailRoom_of_backstep hb) _ _ _ hz.1,
        (sub_le_sub_left hb T.workingAnchor).trans hz.2.1, hz.2.2⟩
    · rw [backgroundTailDomain_outside E l p π u.sign u.label hpre]
      exact Set.mem_univ z
  · intro sign α hpre
    refine ⟨backgroundTailDomain_prefix E l p π sign α hpre, ?_⟩
    intro word
    exact congrFun (backgroundTailRaw_jet_prefix C l p π E sign α hpre) word
  · intro sign α hpre word z
    exact backgroundTailRaw_jet_outside C l p π E sign α hpre word z
  · -- Under the prefix the raw is the background raw evaluation transported along the first
    -- part of `restrictedAtlas_spec` (`backgroundTailRaw`, its `dite` in the prefix case); the
    -- transport keeps the lift, at every label including the leaves.
    intro sign α hpre
    simpa [backgroundTailRaw, hpre, transportLifted]

end Hilbert16.OwningSymbols

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TerminalOpenDomain
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.FreeOwningDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.TailWindow
/-!
# Evaluation of free-node symbol tails

Source: 04-calculus.tex:93–109,356–363.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Moving a lifted evaluation along an equality of domains. -/
private def castDomainEvaluation {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : D = D') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D' input :=
  h ▸ E

private lemma castDomainEvaluation_jet {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : D = D') (E : LiftedEvaluation g D input) :
    (castDomainEvaluation h E).jet = E.jet := by
  cases h
  rfl

private lemma castDomainEvaluation_lift {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : D = D') (E : LiftedEvaluation g D input) :
    (castDomainEvaluation h E).lift = E.lift := by
  cases h
  rfl

/-- Moving a lifted evaluation along an equality of lifted functions. -/
private def castFunctionEvaluation {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input :=
  h ▸ E

private lemma castFunctionEvaluation_jet {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (castFunctionEvaluation h E).jet = E.jet := by
  cases h
  rfl

private lemma castFunctionEvaluation_lift {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (castFunctionEvaluation h E).lift = E.lift := by
  cases h
  rfl

/-- Independent jets of a constant function: the value on the empty word and
zero on every nonempty word. -/
private lemma complexIndependentJet_const {d : ℕ} (v : ℂ)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun _ => v) x = if word = [] then v else 0 := by
  by_cases hw : word = []
  · subst hw
    rfl
  · rw [ite_eq_right hw, independentJet_const_nonempty v word hw]
    rfl

/-- Evaluation of a lifted function that is constant on globally defined
representatives: constants on the empty word and zero elsewhere. -/
private def constantEvaluation {d : ℕ} (g : LiftedFunction Tag d) (t : Tag) (v : ℂ)
    (input : ℂ → ComplexSpace d)
    (cover : ∀ t' : Tag, ∃ r : g.Representative, g.tag r = t' ∧ g.domain r = Set.univ)
    (hvalue : ∀ r x, g.value r x = v) : LiftedEvaluation g Set.univ input := by
  classical
  refine ⟨t, fun word _ => if word = [] then v else 0, ?_⟩
  intro z _
  obtain ⟨r, htag, hdom⟩ := cover t
  refine ⟨Set.univ, r, isOpen_univ, Set.mem_univ z, htag, ?_⟩
  intro w _
  have hfun : g.value r = fun _ => v := funext (fun x => hvalue r x)
  refine ⟨?_, ?_⟩
  · rw [hdom]
    exact Set.mem_univ _
  · intro word
    rw [hfun]
    exact (complexIndependentJet_const v word (input w)).symm

open Classical in
/-- On any finite demand, a free-node symbol tail is evaluated along any test:
by the actual symbol on its owning room and by constants elsewhere.
Source: 04-calculus.tex:93–109,356–363. -/
theorem freeTailEvaluation_exists {C : PacketCore Tag F n b} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {c : ℂ} (V : FreeSymbolAtlas C i slot c)
    (S : PacketRequest m n k b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (room : T.TailRoom S) :
    ∃ L : TailEvalOn S V.atlas E,
      (∀ sign, L.domain sign ⟨i.castSucc, 0⟩ = (T.geometry.room sign i).domain) ∧
      (∀ sign word z, z ∈ (T.geometry.room sign i).domain →
        (L.raw sign ⟨i.castSucc, 0⟩).jet word z =
          (owningDerivativeEvaluation E sign i slot).jet word z) ∧
      (∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ →
        L.domain sign α = Set.univ ∧ ∀ word z,
          (L.raw sign α).jet word z = if word = [] then (if α.2 = 0 then c else 0) else 0) := by
  classical
  let dom : Bool → PacketLabel m → Set ℂ := fun sign α =>
    if α = ⟨i.castSucc, 0⟩ then (T.geometry.room sign i).domain else Set.univ
  have hdom_special : ∀ sign, dom sign ⟨i.castSucc, 0⟩ = (T.geometry.room sign i).domain := by
    intro sign
    exact ite_eq_left rfl
  have hdom_other : ∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ →
      dom sign α = Set.univ := by
    intro sign α h
    exact ite_eq_right h
  let tagOf : Bool → PacketLabel m → Tag := fun sign α =>
    Fin.lastCases (E.terminalLift sign) (fun j => E.lift sign j) α.1
  have htagOf : ∀ sign (j : Fin m) (α : Space j.val),
      tagOf sign ⟨j.castSucc, α⟩ = E.lift sign j := by
    intro sign j α
    exact Fin.lastCases_castSucc j
  let val : PacketLabel m → ℂ := fun α => if α.2 = 0 then c else 0
  let rawFun : ∀ sign (α : PacketLabel m),
      LiftedEvaluation (V.atlas.raw sign α) (dom sign α) T.input := fun sign α =>
    if h : α = ⟨i.castSucc, 0⟩ then
      h.symm ▸ castDomainEvaluation (hdom_special sign).symm
        (castFunctionEvaluation (V.root sign).symm (owningDerivativeEvaluation E sign i slot))
    else
      castDomainEvaluation (hdom_other sign α h).symm
        (constantEvaluation (V.atlas.raw sign α) (tagOf sign α) (val α) T.input
          (V.other_cover sign α h) (V.other_value sign α h))
  have hraw_special : ∀ sign, rawFun sign ⟨i.castSucc, 0⟩ =
      castDomainEvaluation (hdom_special sign).symm
        (castFunctionEvaluation (V.root sign).symm (owningDerivativeEvaluation E sign i slot)) := by
    intro sign
    dsimp only [rawFun]
    exact dite_eq_left rfl
  have hraw_other : ∀ sign α (h : α ≠ ⟨i.castSucc, 0⟩), rawFun sign α =
      castDomainEvaluation (hdom_other sign α h).symm
        (constantEvaluation (V.atlas.raw sign α) (tagOf sign α) (val α) T.input
          (V.other_cover sign α h) (V.other_value sign α h)) := by
    intro sign α h
    dsimp only [rawFun]
    exact dite_eq_right h
  have hraw_special_jet : ∀ sign word z,
      (rawFun sign ⟨i.castSucc, 0⟩).jet word z =
        (owningDerivativeEvaluation E sign i slot).jet word z := by
    intro sign word z
    rw [hraw_special sign, castDomainEvaluation_jet, castFunctionEvaluation_jet]
  have hraw_other_jet : ∀ sign α (h : α ≠ ⟨i.castSucc, 0⟩) word z,
      (rawFun sign α).jet word z = if word = [] then val α else 0 := by
    intro sign α h word z
    rw [hraw_other sign α h, castDomainEvaluation_jet]
    rfl
  have hlift : ∀ sign (j : Fin m) (α : Space j.val),
      (rawFun sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
    intro sign j α
    by_cases h : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
    · have hj : j = i := Fin.castSucc_injective m (congrArg Sigma.fst h)
      rw [h, hraw_special, castDomainEvaluation_lift, castFunctionEvaluation_lift, hj]
      rfl
    · rw [hraw_other sign _ h, castDomainEvaluation_lift, htagOf]
      rfl
  have hrequested : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ S.labels →
        (T.geometry.room sign j).domain ⊆ dom sign ⟨j.castSucc, α⟩ := by
    intro sign j α _
    by_cases h : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
    · have hj : j = i := Fin.castSucc_injective m (congrArg Sigma.fst h)
      rw [h, hdom_special, hj]
    · rw [hdom_other sign _ h]
      exact Set.subset_univ _
  have huses : ∀ u ∈ S.domainUses, u.backgroundNode = none →
      (u.owner.val = u.label.1.val ∨
        (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨
        u.label.1.val = m) →
      (match u.region with
        | .band => (T.geometry.room u.sign u.owner).domain
        | .collar => (T.geometry.room u.sign u.owner).collar
        | .fringe => (T.geometry.room u.sign u.owner).fringe) ⊆ dom u.sign u.label := by
    intro u _ _ hguard
    obtain ⟨usign, ulabel, ubg, uowner, uregion⟩ := u
    by_cases h : ulabel = ⟨i.castSucc, 0⟩
    · subst h
      rw [hdom_special]
      rcases hguard with h1 | ⟨h2, h3⟩ | h4
      · have hval : uowner.val = i.val := h1
        have hown : uowner = i := Fin.ext hval
        subst hown
        cases uregion
        · exact subset_rfl
        · exact fun z hz => hz.1
        · exact fun z hz => hz.1
      · have h2' : uowner.val + 1 = i.val := by simpa using h2
        have hlt : uowner.val + 1 < m := h2'.symm ▸ i.isLt
        have hfin : (⟨uowner.val + 1, hlt⟩ : Fin m) = i := Fin.ext h2'
        subst h3
        exact hfin ▸ T.geometry.fringe_overlap usign uowner hlt
      · have h4' : i.val = m := by simpa using h4
        omega
    · rw [hdom_other usign _ h]
      exact Set.subset_univ _
  have hterminal : ∀ sign (ν : Space m),
      (rawFun sign (PacketLabel.leaf m ν)).lift = E.terminalLift sign := by
    intro sign ν
    have hne : PacketLabel.leaf m ν ≠ ⟨i.castSucc, 0⟩ := by
      intro h
      have hval : m = i.val := by
        simpa [PacketLabel.leaf, Fin.val_last, Fin.val_castSucc] using
          congrArg (fun α : PacketLabel m => α.1.val) h
      have hlt : i.val < m := i.isLt
      omega
    rw [hraw_other sign _ hne, castDomainEvaluation_lift]
    have htag : tagOf sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
      dsimp only [tagOf, PacketLabel.leaf]
      exact Fin.lastCases_last
    rw [htag]
    rfl
  have hopen : ∀ sign α, IsOpen (dom sign α) := by
    intro sign α
    dsimp only [dom]
    split_ifs
    · exact (T.geometry.room sign i).isOpen_domain_TerminalOpenDomain
    · exact isOpen_univ
  refine ⟨⟨room, dom, hopen, rawFun, hlift, hterminal, ⟨[]⟩,
    Filter.Eventually.of_forall (fun _ _ he => by cases he),
    fun sign j α hl _ hz => hrequested sign j α hl
      (T.ownerRegion_onTail_subset room sign j .band hz.1).1, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu hb ho z hz
    apply huses u hu hb ho
    have hr := T.ownerRegion_onTail_subset room u.sign u.owner u.region hz.1
    cases he : u.region <;> rw [he] at hr <;> first | exact hr | exact hr.1
  · intro sign
    exact hdom_special sign
  · intro sign word z _
    exact hraw_special_jet sign word z
  · intro sign α hα
    exact ⟨hdom_other sign α hα, fun word z => hraw_other_jet sign α hα word z⟩

end Hilbert16.OwningSymbols

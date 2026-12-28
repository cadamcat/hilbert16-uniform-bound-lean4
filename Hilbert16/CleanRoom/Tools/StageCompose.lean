import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetainedRecipeSteps
import Hilbert16.CleanRoom.Tools.StageStart
/-! # Composing the pairings of two starts

The old operations of the first start are paired with operations of its new
chart, and those with operations of the chart of the second start. The
composite pairs every old operation with the operation paired with its
partner, and an operation which is quiet for either start stays quiet for the
composite. The maps of the paired stages compose along admitted regimes when
the first start keeps the old free domain.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two ordered correspondences compose: every old element is paired through
its partner, and an element which is quiet for either correspondence is quiet
for the composite. -/
theorem PairedPaths.trans {α β γ : Type*} {R₁ : α → β → Prop} {Q₁ : β → Prop}
    {R₂ : β → γ → Prop} {Q₂ : γ → Prop} {R : α → γ → Prop} {Q : γ → Prop}
    {ys : List β} {zs : List γ} (second : PairedPaths R₂ Q₂ ys zs) :
    ∀ {xs : List α}, PairedPaths R₁ Q₁ xs ys →
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, R₁ x y → R₂ y z → R x z) →
      (∀ y ∈ ys, ∀ z ∈ zs, Q₁ y → R₂ y z → Q z) →
      (∀ z ∈ zs, Q₂ z → Q z) → PairedPaths R Q xs zs := by
  induction second with
  | nil =>
    intro xs first _ _ _
    cases first
    exact .nil
  | @pair y z ys zs r rest ih =>
    intro xs first comp quiet₁ quiet₂
    cases first with
    | pair r₁ rest₁ =>
      exact .pair (comp _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) r₁ r)
        (ih rest₁
          (fun x hx y hy z hz => comp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z
            (List.mem_cons_of_mem _ hz))
          (fun y hy z hz => quiet₁ y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
          (fun z hz => quiet₂ z (List.mem_cons_of_mem _ hz)))
    | quiet q₁ rest₁ =>
      exact .quiet (quiet₁ _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) q₁ r)
        (ih rest₁
          (fun x hx y hy z hz => comp x hx y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
          (fun y hy z hz => quiet₁ y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
          (fun z hz => quiet₂ z (List.mem_cons_of_mem _ hz)))
  | @quiet z ys zs q₂ rest ih =>
    intro xs first comp quiet₁ quiet₂
    exact .quiet (quiet₂ _ (List.mem_cons_self ..) q₂)
      (ih first (fun x hx y hy z hz => comp x hx y hy z (List.mem_cons_of_mem _ hz))
        (fun y hy z hz => quiet₁ y hy z (List.mem_cons_of_mem _ hz))
        (fun z hz => quiet₂ z (List.mem_cons_of_mem _ hz)))

variable {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}

/-- A position quiet for the second start is quiet for the composite: its
added name is outside the names of the second start, so outside those of the
composite. -/
theorem quietWithNames_compose_right {i : Instruction} (h : q.quietWithNames i) :
    (p.compose q).quietWithNames i := by
  unfold quietWithNames at h ⊢
  obtain ⟨qu, names⟩ := h
  refine ⟨qu, ?_⟩
  cases i
  case absorb c n' m' k' f =>
    rintro ⟨j, hj⟩
    exact names ⟨p.slot j, hj⟩
  all_goals trivial

set_option backward.isDefEq.respectTransparency false in
/-- A position quiet for the first start, paired by the second start, gives a
position quiet for the composite. -/
theorem quietWithNames_compose_left {t : ℕ → ℕ} {y : Position source (I.n+I.k)}
    {z : Position source (J.n+J.k)} (h : p.quietWithNames y.instruction)
    (pair : q.EmbeddedFreeStep t y z) : (p.compose q).quietWithNames z.instruction := by
  obtain ⟨g,_,_,_,step,_,store,_,_⟩ := pair
  unfold quietWithNames at h ⊢
  rcases step with ⟨f,hy,hz⟩ | ⟨_,_,_,_,hy,_,_⟩ | ⟨_,_,hy,_⟩ |
    ⟨_,_,_,_,hy,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hy,_,_⟩ |
    ⟨_,_,_,_,hy,hz,_,_⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩
  · rw [hy] at h store
    obtain ⟨_, names⟩ := h
    obtain ⟨l, hl, hw⟩ := store
    rw [hz]
    refine ⟨trivial, ?_⟩
    rintro ⟨j, hj⟩
    change (q.slot (p.slot j)).val = z.before.d+1 at hj
    have same : p.slot j = l := q.slot.injective (Fin.ext (hj.trans hw.symm))
    exact names ⟨j, (congrArg Fin.val same).trans hl⟩
  · rw [hy] at h
    exact False.elim h.1
  · rw [hy] at h
    exact False.elim h.1
  · rw [hy] at h
    exact False.elim h.1
  · rw [hy] at h
    exact False.elim h.1
  · rw [hz]
    exact ⟨trivial, trivial⟩
  · rw [hz]
    exact ⟨trivial, trivial⟩
  · rw [hy] at h
    exact False.elim h.1

set_option backward.isDefEq.respectTransparency false in
/-- The name stored at a paired position of the composite is the name the
second start gives to the name stored by the first. -/
theorem EmbeddedFreeStep.compose_store {x : Position source (X.n+X.k)}
    {y : Position source (I.n+I.k)} {z : Position source (J.n+J.k)}
    {g₁ : Retention x.before y.before}
    (step₁ : g₁.step x.instruction y.instruction)
    (store₁ : match x.instruction with
      | .absorb _ => ∃ j : Fin (X.d+1), j.val=x.before.d+1 ∧ (p.slot j).val=y.before.d+1
      | _ => True)
    (store₂ : match y.instruction with
      | .absorb _ => ∃ j : Fin (I.d+1), j.val=y.before.d+1 ∧ (q.slot j).val=z.before.d+1
      | _ => True) :
    match x.instruction with
      | .absorb _ => ∃ j : Fin (X.d+1), j.val=x.before.d+1 ∧ ((p.compose q).slot j).val=z.before.d+1
      | _ => True := by
  rcases step₁ with ⟨f,hx,hy⟩ | ⟨_,_,_,_,hx,_,_⟩ | ⟨_,_,hx,_⟩ |
    ⟨_,_,_,_,hx,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hx,_,_⟩ |
    ⟨_,_,_,_,hx,_,_,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩
  · rw [hx] at store₁ ⊢
    rw [hy] at store₂
    obtain ⟨j, hj, hv⟩ := store₁
    obtain ⟨l, hl, hw⟩ := store₂
    have same : l = p.slot j := Fin.ext (hl.trans hv.symm)
    subst same
    exact ⟨j, hj, hw⟩
  all_goals (rw [hx]; trivial)

set_option backward.isDefEq.respectTransparency false in
/-- The pairings of two starts compose, given that the second holds along
its admitted regimes and that admission by the composite passes to it. -/
theorem EmbeddedFreeSteps.compose {s t : ℕ → ℕ} (first : p.EmbeddedFreeSteps s)
    (second : q.EmbeddedFreeSteps t) (stage : q.SameStage t) (hh : q.MatchesAlongFree)
    (transfer : p.AdmitsThrough q) : (p.compose q).EmbeddedFreeSteps (s ∘ t) := by
  unfold EmbeddedFreeSteps at first second ⊢
  refine PairedPaths.trans second first ?_ ?_ ?_
  · intro x hx y hy z hz r₁ r₂
    obtain ⟨g₁,s₁,same₁,keep₁,step₁,slots₁,store₁,clock₁,maps₁⟩ := r₁
    obtain ⟨g₂,s₂,same₂,keep₂,step₂,slots₂,store₂,clock₂,maps₂⟩ := r₂
    refine ⟨g₁.compose g₂, s₁ ∘ s₂, same₁.compose same₂,
      keep₁.compose keep₂ (Endpoint.before_earlier hx) (Endpoint.before_earlier hy)
        (Endpoint.before_earlier hz),
      step₁.compose step₂, SlotsAlong.compose slots₁ slots₂,
      EmbeddedFreeStep.compose_store step₁ store₁ store₂, ?_, ?_⟩
    · filter_upwards [stage.1.tendsto_atTop.eventually clock₁, clock₂] with a h₁ h₂
      simp only [Function.comp_apply]
      rw [h₂, h₁]
    · refine (AlongFree.compose maps₁ maps₂ hh transfer).mono fun u ⟨e₂, e₁⟩ => ?_
      simp only [compose_project, Function.comp_apply]
      rw [e₂]
      exact e₁
  · intro y _ z _ quiet r
    exact quietWithNames_compose_left quiet r
  · intro z _ quiet
    exact quietWithNames_compose_right quiet

/-- A closed start from its start at the stage and a start of the same kind
at every strictly earlier chart. -/
theorem ClosedStart.of_family {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (here : p.StageStart s)
    (family : ∀ x (hx : x ∈ X.path), ∃ (I : Endpoint source) (before : I.Earlier D)
      (q : Retention x.before I) (t : ℕ → ℕ), q.ClosedStart t ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
        (∀ᶠ a in atTop, t (I.indexAt D before a) = x.before.indexAt X (Endpoint.before_earlier hx) (s a)) ∧
        p.AlongFree fun z => q.project (I.inputAt D before z) =
          x.before.inputAt X (Endpoint.before_earlier hx) (p.project z)) :
    p.ClosedStart s := by
  choose chart before q t closed insertion slots clock maps using family
  exact .stage here chart before q t closed insertion slots clock maps

/-- Starts at one stage compose, the second holds along its admitted regimes,
and admission by the composite passes to the second. -/
def StagesCompose (source : RootCertificate P A) : Prop :=
  ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {s t : ℕ → ℕ},
    p.StageStart s → q.StageStart t →
      (p.compose q).StageStart (s ∘ t) ∧ q.MatchesAlongFree ∧ p.AdmitsThrough q

set_option backward.isDefEq.respectTransparency false in
/-- Two closed starts compose stage by stage: at an earlier chart of the old
chart, the start of the first at its matched chart is composed with the start
of the second at the chart matched to that one. -/
theorem ClosedStart.compose (stages : StagesCompose source) {X D : Endpoint source}
    {p : Retention X D} {s : ℕ → ℕ} (first : p.ClosedStart s) :
    ∀ {J : Endpoint source} {q : Retention D J} {t : ℕ → ℕ}, q.ClosedStart t →
      (p.compose q).ClosedStart (s ∘ t) := by
  induction first with
  | unchanged X =>
    intro J q t second
    exact second
  | @stage X D p s here chart before q₁ t₁ closed₁ ins₁ slots₁ clock₁ maps₁ ih =>
    intro J q t second
    have whole := second
    cases second with
    | unchanged _ =>
      exact (ClosedStart.stage here chart before q₁ t₁ closed₁ ins₁ slots₁ clock₁ maps₁ : p.ClosedStart s)
    | stage here₂ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨composite, hh, transfer⟩ := stages p q here here₂
      refine ClosedStart.of_family composite fun x hx => ?_
      obtain ⟨I₂, b₂, r, u, closedR, insR, slotsR, clockR, mapsR⟩ := whole.ancestor (before x hx)
      refine ⟨I₂, b₂, (q₁ x hx).compose r, t₁ x hx ∘ u, ih x hx closedR,
        (ins₁ x hx).compose insR (Endpoint.before_earlier hx) (before x hx) b₂,
        SlotsAlong.compose (slots₁ x hx) slotsR, ?_, ?_⟩
      · filter_upwards [here₂.1.1.tendsto_atTop.eventually (clock₁ x hx), clockR] with a h₁ h₂
        simp only [Function.comp_apply]
        rw [h₂, h₁]
      · refine (AlongFree.compose (maps₁ x hx) mapsR hh transfer).mono fun z ⟨e₂, e₁⟩ => ?_
        simp only [compose_project, Function.comp_apply]
        rw [e₂]
        exact e₁

#print axioms ClosedStart.of_family
#print axioms ClosedStart.compose

#print axioms PairedPaths.trans
#print axioms quietWithNames_compose_right
#print axioms quietWithNames_compose_left
#print axioms EmbeddedFreeStep.compose_store
#print axioms EmbeddedFreeSteps.compose

end Hilbert16.CleanRoom.Retention

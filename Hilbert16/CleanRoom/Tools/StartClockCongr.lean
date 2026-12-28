import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.RetainedRecipeSteps
/-! # The clock of a start is read only on a tail

A start compares the two calculations at late indices only: its clock
enters through its monotonicity and through eventual identities. A clock
which is increasing and agrees with it eventually gives the same start,
unless the start is the unchanged chart. A start does not shorten the
history.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,256–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub sub' : ℕ → ℕ}

/-- Strengthen both relations of paired paths along the members of the lists. -/
private theorem pairedPaths_mono.{u, v} {α : Type u} {β : Type v} {R R' : α → β → Prop} {Q Q' : β → Prop}
    {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys) (hR : ∀ x ∈ xs, ∀ y ∈ ys, R x y → R' x y)
    (hQ : ∀ y ∈ ys, Q y → Q' y) : PairedPaths R' Q' xs ys := by
  induction h with
  | nil => exact .nil
  | @pair x y xs ys rel rest ih =>
    exact .pair (hR x List.mem_cons_self y List.mem_cons_self rel)
      (ih (fun a ha b hb => hR a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun b hb => hQ b (List.mem_cons_of_mem _ hb)))
  | @quiet y xs ys q rest ih =>
    exact .quiet (hQ y List.mem_cons_self q)
      (ih (fun a ha b hb => hR a ha b (List.mem_cons_of_mem _ hb))
        (fun b hb => hQ b (List.mem_cons_of_mem _ hb)))

theorem SameStage.congr_clock (h : p.SameStage sub) (mono : StrictMono sub')
    (ev : ∀ᶠ a in atTop, sub' a = sub a) : p.SameStage sub' := by
  obtain ⟨_,hits,time,room,arrays⟩ := h
  refine ⟨mono,?_,?_,room,arrays⟩
  · filter_upwards [hits,ev] with a ha he
    rw [he]
    exact ha
  · filter_upwards [time,ev] with a ha he
    rw [he]
    exact ha

theorem PlainSteps.congr_clock (h : p.PlainSteps sub) (ev : ∀ᶠ a in atTop, sub' a = sub a) :
    p.PlainSteps sub' := by
  obtain ⟨skip,hs,sel,pairs⟩ := h
  refine ⟨skip,hs,sel,pairs.imp ?_⟩
  rintro old new ⟨g,s,same,ins,step,clock,maps⟩
  refine ⟨g,s,same,ins,step,?_,maps⟩
  filter_upwards [clock,ev] with a ha he
  rw [he]
  exact ha

theorem EmbeddedSteps.congr_clock (h : p.EmbeddedSteps sub) (ev : ∀ᶠ a in atTop, sub' a = sub a) :
    p.EmbeddedSteps sub' := by
  unfold EmbeddedSteps at h ⊢
  refine pairedPaths_mono h ?_ (fun _ _ q => q)
  rintro old _ new _ ⟨g,s,same,ins,step,slots,stored,clock,maps⟩
  refine ⟨g,s,same,ins,step,slots,stored,?_,maps⟩
  filter_upwards [clock,ev] with a ha he
  rw [he]
  exact ha

theorem Chronological.congr_clock (h : p.Chronological sub) (mono : StrictMono sub')
    (ev : ∀ᶠ a in atTop, sub' a = sub a) : p.Chronological sub' :=
  ⟨h.1.congr_clock mono ev,h.2.1,h.2.2.imp (·.congr_clock ev) (·.congr_clock ev)⟩

/-- A start whose old history is shorter than its new one keeps its start
for any increasing clock which agrees with its clock eventually. -/
theorem Starts.congr_clock (h : p.Starts sub) (mono : StrictMono sub')
    (ev : ∀ᶠ a in atTop, sub' a = sub a) (shorter : E.path.length < D.path.length) :
    p.Starts sub' := by
  rcases h with ⟨eq,_,_⟩ | ⟨chron,formulas,leading,first⟩
  · subst eq
    exact absurd shorter (lt_irrefl _)
  · exact Or.inr ⟨chron.congr_clock mono ev,formulas,leading,first⟩

/-- Paired paths keep every old position. -/
theorem _root_.Hilbert16.CleanRoom.PairedPaths.length_le.{u, v} {α : Type u} {β : Type v}
    {R : α → β → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => exact le_rfl
  | pair _ _ ih => simpa using ih
  | quiet _ _ ih => simp only [List.length_cons]; omega

/-- A start does not shorten the history. -/
theorem Starts.path_length_le (h : p.Starts sub) : E.path.length ≤ D.path.length := by
  rcases h with ⟨eq,_,_⟩ | ⟨chron,_,_,_⟩
  · subst eq
    exact le_rfl
  · rcases chron.2.2 with ⟨skip,_,_,pairs⟩ | steps
    · have := pairs.length_eq
      simp only [List.length_drop] at this
      omega
    · unfold EmbeddedSteps at steps
      exact PairedPaths.length_le steps

#print axioms SameStage.congr_clock
#print axioms PlainSteps.congr_clock
#print axioms EmbeddedSteps.congr_clock
#print axioms Chronological.congr_clock
#print axioms Starts.congr_clock
#print axioms PairedPaths.length_le
#print axioms Starts.path_length_le

end Hilbert16.CleanRoom.Retention

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestRightSelection
/-! # A comparison continued by a store and a selection of its new chart

A store and a selection of the new chart keep every retained name and
input of a comparison. A chronological comparison with a primitive match
of the first charts stays a start, on the clock read through the store and
the selection; its comparison along the free room and its local relations
along admitted regimes are kept.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,256–262,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

/-- A chronological comparison with a primitive match of the first charts
stays a start after a selection of its new chart. -/
theorem selectRight_starts (p : Retention E D) {sub t : ℕ → ℕ} (ht : StrictMono t)
    (same : p.Chronological sub)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    (p.selectRight ht).Starts (sub ∘ t) := by
  have chron := p.selectRight_chronological ht same
  refine Or.inr ⟨chron,chron.1.formulas,chron.1.leading,?_⟩
  apply Retention.firstCompared_of_primitive
  rw [Endpoint.first_selectAnchors]
  exact primitive

/-- A selection of the new chart keeps the comparison along the free room. -/
theorem MatchesAlongFree.selectRight {p : Retention E D} (h : p.MatchesAlongFree) {t : ℕ → ℕ}
    (ht : StrictMono t) : (p.selectRight ht).MatchesAlongFree := h

/-- A selection of the new chart keeps every local relation along admitted
regimes. -/
theorem AlongFree.selectRight {p : Retention E D} {test : Space (D.n+D.k) → Prop} (h : p.AlongFree test)
    {t : ℕ → ℕ} (ht : StrictMono t) : (p.selectRight ht).AlongFree test := h

/-- Subsequence extraction transfers a local relation along admitted regimes
to any sequence whose every subsequence contains an actual regime. -/
theorem AlongFree.on_sequence_StoredSelectedComparison {p : Retention E D} {test : Space (D.n+D.k) → Prop} (h : p.AlongFree test)
    (x : ℕ → Space (D.n+D.k))
    (lift : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt D.field.core (x ∘ φ ∘ s)) :
    ∀ᶠ a in atTop, p.FreeAdmitted (x a) → ∀ᶠ y in 𝓝 (x a), test y := by
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,_,W,eq⟩ := lift φ hφ
  refine ⟨s,?_⟩
  have cmp := h W
  rw [eq] at cmp
  exact cmp

/-- A local relation along admitted regimes is read along the regimes of a
chart mapped into the room with the same free inputs. -/
theorem AlongFree.pullback_free {p : Retention E D} {test : Space (D.n+D.k) → Prop} (h : p.AlongFree test)
    {Tag : Type} {l : ℕ} {c : Space l} {K : PacketCore Tag D.F l c}
    (π : Space (l+D.k) → Space (D.n+D.k))
    (inside : ∀ x ∈ K.realDomain, π x ∈ D.field.core.realDomain)
    (free : ∀ x j, π x (Fin.natAdd D.n j) = x (Fin.natAdd l j))
    (ord : ∀ W : PacketRegimeWitness K, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun a j => π (W.point (s a)) (Fin.castAdd D.k j)) atTop (𝓝 D.b))
    (W : PacketRegimeWitness K) :
    ∀ᶠ a in atTop, p.FreeAdmitted (π (W.point a)) → ∀ᶠ y in 𝓝 (π (W.point a)), test y := by
  apply h.on_sequence_StoredSelectedComparison (π ∘ W.point)
  intro φ hφ
  obtain ⟨s,hs,lim⟩ := ord (reindex W φ hφ)
  obtain ⟨t,ht,regime⟩ := regimeAt_of_free (reindex (reindex W φ hφ) s hs) D.field.core
    (fun a => π (W.point (φ (s a)))) (fun a => inside _ (W.admissible _)) lim (fun a j => free _ j)
  exact ⟨s ∘ t,hs.comp ht,regime⟩

variable (f : PacketFormula (D.d+1) D.n D.m D.k) (admitted : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

/-- A chronological comparison with a primitive match of the first charts
stays a start after a store and a selection of its new chart. -/
theorem stored_selected_starts (p : Retention E D) {sub t : ℕ → ℕ} (ht : StrictMono t)
    (same : p.Chronological sub)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ((p.storeRight f admitted ok pos can).selectRight ht).Starts ((sub ∘ storeClock f ok can) ∘ t) := by
  apply selectRight_starts _ ht (p.storeRight_chronological f admitted ok pos can same)
  rw [rightStored_first]
  exact primitive

set_option backward.isDefEq.respectTransparency false in
/-- A store of the new chart keeps every local relation along admitted
regimes. -/
theorem AlongFree.storeRight {p : Retention E D} {test : Space (D.n+D.k) → Prop} (h : p.AlongFree test) :
    (p.storeRight f admitted ok pos can).AlongFree test := by
  let Y := rightStored f admitted ok pos can
  let restriction := Stage.store_restriction D.slots D.anchors f ok D.history.ready can
  intro W
  exact h.pullback_free (K := Y.field.core) id
    (fun x hx => restriction.real_subset hx) (fun _ _ => rfl)
    (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W

#print axioms AlongFree.on_sequence_StoredSelectedComparison
#print axioms AlongFree.pullback_free
#print axioms AlongFree.storeRight
#print axioms selectRight_starts
#print axioms MatchesAlongFree.selectRight
#print axioms AlongFree.selectRight
#print axioms stored_selected_starts

end Hilbert16.CleanRoom.Retention

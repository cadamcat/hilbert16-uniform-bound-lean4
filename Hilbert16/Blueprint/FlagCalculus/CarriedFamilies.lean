import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The controlled families which a chart carries

A controlled family of a finite request is taken over the constructed free paths, in the fixed angular
rooms, with the real backgrounds of the chart along its rays and with the ordinary Taylor comparison of the
request. The angular rooms are a condition of their own (`ControlledPacketTests.InAngularRooms`). The other
conditions are stated here. They do not read a packet response, its estimates or a later choice.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:91–112`;
`04-calculus.tex:46–77,663–694,795–811`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The free logarithms follow the explicit rules with tunings at most one. A cap keeps a free gap below
a fixed small multiple of the leading child of the last dependent node, and this multiple is chosen first.
The source asks for a saturated scale sequence (`02-flags.tex:51–71,286–336`). This rule does not: the far
families of `exists_farFamily` (CleanRoom/Calculus/FarFamily.lean) run on mixtures of a saturated sequence
with far points, which are not saturated (the example is in its docstring), and no reader needs saturation.
Source: `02-flags.tex:305–336,793–835`. -/
def TunedFreeRules (P : FreePath F) : Prop :=
  ∃ (A : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ),
    (∀ l : Fin k, GlobalFreeNodeRule A q P B tuning l) ∧ ∀ l, tuning l ≤ 1

theorem TunedFreeRules.follows {P : FreePath F} (h : TunedFreeRules P) : FollowsFreeRules P := by
  obtain ⟨A, q, B, tuning, rules, _⟩ := h
  exact ⟨A, q, B, tuning, rules⟩

/-- The free logarithms follow the explicit rules with small tunings (`FlagSignature.SmallTuning`), only the free nodes
carry marks, and the window of the rules reaches down to the cut: the column at which the tunings are compared lies at or before it. That the
path is defined at the column is a fact of its test (`FlagGeometry.path_start`), not of the chart: each path is
constructed over the backstep which its test needs (`02-flags.tex:286–290,316–321`), and each member of a controlled
family has its own forward domain from the prescribed backstep on (`04-calculus.tex:48–53`). The comparison made at the
column stays readable after the start: there the free reference logarithms are at least their values at the column. The
path is constructed from the column on, where its logarithms increase; a later start keeps this, since the reference
logarithms stay the same functions.
Source: `02-flags.tex:286–336`; `04-calculus.tex:46–57`. -/
def ExplicitRulesTo (P : FreePath F) (cut : ℝ) : Prop :=
  ∃ (A : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ),
    (∀ l : Fin k, GlobalFreeNodeRule A q P B tuning l) ∧ (∀ l, F.SmallTuning (tuning l)) ∧
      (∀ i, i ∉ Set.range F.freeNode → P.uncappedAnchor i = none) ∧
      (∀ (l : Fin k) (u : ℝ), P.start < u → P.anchor - B ≤ u →
        P.referenceLog (F.freeNode l) (P.anchor - B) ≤ P.referenceLog (F.freeNode l) u) ∧ P.anchor - B ≤ cut

/-- A path which follows the explicit rules down to a cut is tuned. -/
theorem ExplicitRulesTo.tuned {P : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut) : TunedFreeRules P := by
  obtain ⟨A, q, B, tuning, rules, small, _⟩ := h
  exact ⟨A, q, B, tuning, rules, fun l => (small l).le_one⟩

/-- The window of the rules reaches down to every later cut. -/
theorem ExplicitRulesTo.mono {P : FreePath F} {cut cut' : ℝ} (h : ExplicitRulesTo P cut) (later : cut ≤ cut') :
    ExplicitRulesTo P cut' := by
  obtain ⟨A, q, B, tuning, rules, small, marks, low, column⟩ := h
  exact ⟨A, q, B, tuning, rules, small, marks, low, column.trans later⟩

/-- The rules read the free logarithms, the anchor, the marks and the reference logarithms of the path; a path which
starts no earlier keeps them, as after a start advance. -/
theorem ExplicitRulesTo.of_same {P Q : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut)
    (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor) (marks : Q.uncappedAnchor = P.uncappedAnchor)
    (real : Q.referenceLog = P.referenceLog) (start : P.start ≤ Q.start) : ExplicitRulesTo Q cut := by
  obtain ⟨A, q, B, tuning, rules, small, dependent, low, column⟩ := h
  have scale : Q.scale = P.scale := by
    funext j u
    simp only [FreePath.scale, real]
  refine ⟨A, q, B, tuning, fun l => ?_, small, fun i notFree => (congrFun marks i).trans (dependent i notFree),
    fun l u after forward => ?_, ?_⟩
  · simpa only [GlobalFreeNodeRule, free, anchor, marks, scale] using rules l
  · rw [real, anchor]
    exact low l u (start.trans_lt after) (by rw [← anchor]; exact forward)
  · rw [anchor]
    exact column

/-- The real room and the real backgrounds of a chart, and a bound of the side powers, which packet data fix
before every finite request. Every saturated real sequence of the core at its ordinary point enters the room, and
the chart has the real backgrounds of the core at the common points. A later cut of the core keeps the chart.
Source: `02-flags.tex:33–71,597–617,659–697`; `04-calculus.tex:36–57,223–241`. -/
structure FamilyCarrier (C : PacketCore Tag F n b) where
  room : Set (Space (n + k))
  background : Space (n + k) → Space m
  agrees : ∀ x ∈ C.realDomain, x ∈ room → background x = C.realBackgroundFunction x
  reached : ∀ (x : ℕ → Space (n + k)) (S : FlagSequence F), (∀ q, x q ∈ C.realDomain) →
    Tendsto (fun q => fun j : Fin n => x q (Fin.castAdd k j)) atTop (𝓝 b) → Saturated S →
    (∀ q, S.scale q = C.realScaleFunction (x q)) → (∀ q, S.background q = C.realBackgroundFunction (x q)) →
    ∀ᶠ q in atTop, x q ∈ room
  sidePower : ℝ
  side_room : 2 < sidePower

/-- The real room and the real backgrounds of the core itself. -/
def FamilyCarrier.own (C : PacketCore Tag F n b) : FamilyCarrier C where
  room := C.realDomain
  background := C.realBackgroundFunction
  agrees := fun _ _ _ => rfl
  reached := fun _ _ inside _ _ _ _ => Eventually.of_forall inside
  sidePower := 3
  side_room := by norm_num

/-- A controlled family over paths which follow the explicit rules down to the cut of their tests, with side powers at
most `sidePower`, with the given real backgrounds along the worked rays in the given real room, and with the ordinary
Taylor controls at the order of its request. Every test runs on a path constructed for the backstep which its request
needs (`02-flags.tex:286–336`).
Source: `02-flags.tex:286–336,597–617,659–697`; `04-calculus.tex:46–77,663–694,795–811`. -/
structure CarriedFamily (room : Set (Space (n + k))) (background : Space (n + k) → Space m) (sidePower : ℝ)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) : Prop where
  tuned : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - W.backstep)
  side_power : ∀ i, (A.test i).geometry.sidePower ≤ sidePower
  references : ∀ i (t : ℝ), (A.test i).workingAnchor - W.backstep < t →
    Fin.append ((A.test i).ordinary.real_reference t) (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re) ∈ room ∧
      (A.test i).path.referenceBackground t = background
        (Fin.append ((A.test i).ordinary.real_reference t) fun j => (Complex.exp ((A.test i).path.freeLog t j)).re)
  taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)

/-- The old form: the paths of a carried family follow the tuned free rules. -/
theorem CarriedFamily.tunedRules {room : Set (Space (n + k))} {background : Space (n + k) → Space m}
    {sidePower : ℝ} {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    (h : CarriedFamily room background sidePower A) (i : ι) : TunedFreeRules (A.test i).path :=
  (h.tuned i).tuned

/-- The families carried by the chart of packet data.
Source: `02-flags.tex:305–336,597–617,659–697`; `04-calculus.tex:46–77,663–694,795–811`. -/
abbrev FamilyCarrier.Carries {C : PacketCore Tag F n b} (V : FamilyCarrier C) {W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι) : Prop :=
  CarriedFamily V.room V.background V.sidePower A

/-- A core with the same real scales and backgrounds on a smaller real room keeps the chart. The same families
are carried after the transfer. Source: `04-calculus.tex:36–57,223–241`. -/
def FamilyCarrier.transfer {C : PacketCore Tag F n b} (V : FamilyCarrier C) (D : PacketCore Tag' F n b)
    (inside : D.realDomain ⊆ C.realDomain)
    (scale : Set.EqOn D.realScaleFunction C.realScaleFunction D.realDomain)
    (background : Set.EqOn D.realBackgroundFunction C.realBackgroundFunction D.realDomain) : FamilyCarrier D where
  room := V.room
  background := V.background
  agrees := fun x hx common => (V.agrees x (inside hx) common).trans (background hx).symm
  reached := fun x S admissible converges saturated scales backgrounds =>
    V.reached x S (fun q => inside (admissible q)) converges saturated
      (fun q => (scales q).trans (scale (admissible q))) fun q => (backgrounds q).trans (background (admissible q))
  sidePower := V.sidePower
  side_room := V.side_room

#print axioms TunedFreeRules.follows
#print axioms ExplicitRulesTo.of_same
#print axioms CarriedFamily.tunedRules
#print axioms FamilyCarrier.transfer

end Hilbert16.Blueprint

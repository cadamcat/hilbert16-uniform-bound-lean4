import Hilbert16.Blueprint.Elimination.Normalization.ExistsTailTargets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestLiteralCutObstruction
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Transport
/-! # Admission by closed starts

A closed start admits every regime of its new chart: along every regime, the
free inputs read through the free embedding lie eventually in the free room
of the old chart. Along the pairing the old free room changes only at a store,
at a cut and at a solve. Every regime of the chart before a store enters the
stored room (cofinality), a paired cut is contained in the old cut, and every
regime of the chart before a solve enters the solved room with the unknowns
erased. The regime of the old chart before the last operation is the
projection of a regime of the new one, through the comparison at that stage,
which is closed and admits by induction. Hence admission passes through every
composite of closed starts.
Source: `03-separation.tex:78–112`, `04-calculus.tex:280–313,623–650,1107–1137`,
`05-elimination.tex:233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every regime of the chart before a solve, with the unknowns erased, enters
the room of the solved chart on a tail. -/
def SolvedRoomCofinal (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {M K l q d : ℕ} {G : FlagSignature M K} {c : Space l} {u : Space q}
    {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c u)} {B : PacketRegimeWitness (Y 0).core}
    (H : StageHistory source Y B) (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (W : PacketRegimeWitness (Y 0).core),
    ∀ᶠ a in atTop, eraseGraphState (W.point a) ∈
      (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core.realDomain

/-- Every regime of a chart enters the room of a restriction on a tail. -/
theorem restriction_eventually_mem {Tag : Type} {M K N : ℕ} {G : FlagSignature M K} {c : Space N}
    {C D : PacketCore Tag G N c} (r : PacketRestriction C D) (W : PacketRegimeWitness C) :
    ∀ᶠ a in atTop, W.point a ∈ D.realDomain := by
  obtain ⟨O⟩ := PacketRequest.nonempty M N K c
  obtain ⟨O', _, cof⟩ := r.cofinal O
  obtain ⟨L, Tg, hT⟩ := PacketRegimeWitness.exists_tail_targets W O'
  obtain ⟨L', hL⟩ := eventually_atTop.mp (cof Tg)
  refine eventually_atTop.mpr ⟨L' + L, fun a ha => ?_⟩
  have h := hL (a - L) (by omega)
  rwa [hT, Nat.sub_add_cancel (by omega)] at h

private theorem free_val {a a' c c' : ℕ} (f : Fin a ↪o Fin c) (f' : Fin a' ↪o Fin c')
    (h : HEq f f') (ha : a = a') (hc : c = c') (j : Fin a) : (f j).val = (f' (Fin.cast ha j)).val := by
  subst ha
  subst hc
  rw [eq_of_heq h]
  rfl

/-- After a cut, the free inputs of the new chart lie in the cut room. -/
private theorem narrow_free_room {V₀ V₁ : Endpoint source} {i : Instruction} (step : ActualStep V₀ V₁ i)
    {U : Set (Space V₀.n)} {W : Set (Space V₀.k)} (eq : i = .narrow U W) :
    ∃ hk : V₁.k = V₀.k, ∀ z ∈ V₁.field.core.realDomain,
      (fun j => z (Fin.natAdd V₁.n (Fin.cast hk.symm j))) ∈ W := by
  cases step with
  | narrow E U' W' cut points =>
    obtain ⟨_, _, _, w⟩ := Instruction.narrow.inj eq
    rw [← eq_of_heq w]
    exact ⟨rfl, fun z hz => hz.2⟩
  | move _ M ok points =>
    rcases V₀ with ⟨Tag, M₀, K, N, d, G, c, Y, B, H⟩
    cases M <;> simp [Move.instruction] at eq
  | absorb | solve | adjust | select => contradiction

namespace Retention

/-- A comparison admits every regime of its new chart. -/
def AdmitsAll {E D : Endpoint source} (g : Retention E D) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, g.FreeAdmitted (W.point a)

/-- A second comparison which admits every regime passes admission on. -/
theorem AdmitsAll.admitsThrough {X E D : Endpoint source} {q : Retention E D} (h : q.AdmitsAll)
    (p : Retention X E) : p.AdmitsThrough q :=
  fun W => (h W).mono fun _ adm _ => adm

theorem freeAdmitted_iff {E D : Endpoint source} (g : Retention E D) (z : Space (D.n+D.k)) :
    g.FreeAdmitted z ↔ (fun j => z (Fin.natAdd D.n (g.free j))) ∈ E.field.core.freeDomain := by
  have e : E.field.freeInput (g.project z) = fun j => z (Fin.natAdd D.n (g.free j)) := by
    funext j
    simp [RealPacketField.freeInput, project, Fin.append_right]
  unfold FreeAdmitted
  rw [e]

/-- A point projected into the old room is admitted. -/
theorem freeAdmitted_of_mem {E D : Endpoint source} (g : Retention E D) {z : Space (D.n+D.k)}
    (h : g.project z ∈ E.field.core.realDomain) : g.FreeAdmitted z :=
  ((E.field.core.real_domain_product _).mp h).2

/-- The unchanged start admits every regime. -/
theorem identity_admitsAll (X : Endpoint source) : (Retention.identity X).AdmitsAll :=
  fun W => Eventually.of_forall fun a =>
    freeAdmitted_of_mem _ (by rw [identity_project]; exact W.admissible a)

/-- A closed start whose old chart is a front run admits every regime. -/
theorem admitsAll_front {flag : StoreFlag} {U V : Endpoint source} {g : Retention U V} {t : ℕ → ℕ} {strict : Bool}
    (cl : Closed g t strict)
    (front : ∀ i ∈ U.instructions, i.Front) : g.AdmitsAll := by
  cases cl with
  | unchanged _ => exact identity_admitsAll _
  | stage here pairs =>
    obtain ⟨_, _, maps⟩ := here.frontRoom.apply (fun i hi => .inl (front i hi))
    exact fun W => Eventually.of_forall fun a => freeAdmitted_of_mem g (maps (W.admissible a))

/-- A closed comparison which admits every regime carries every regime, along
a subsequence, to a regime of its old chart. -/
theorem Closed.projects {flag : StoreFlag} {U V : Endpoint source} {g : Retention U V} {t : ℕ → ℕ} {strict : Bool}
    (cl : Closed g t strict)
    (adm : g.AdmitsAll) (W : PacketRegimeWitness V.field.core) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt U.field.core (g.project ∘ W.point ∘ s) := by
  cases cl with
  | unchanged X =>
    refine ⟨id, strictMono_id, W, ?_⟩
    funext a
    simp [identity_project]
  | stage here pairs =>
    have near : ∀ᶠ a in atTop, g.project (W.point a) ∈ U.field.core.realDomain ∧
        ∀ᶠ x in 𝓝 (W.point a), x ∈ V.field.core.realDomain ∧
          g.project x ∈ U.field.core.realDomain ∧ V.input x = U.input (g.project x) ∧
          g.matchesAt x := by
      filter_upwards [here.matchesAlongFree W, adm W] with a nearA move
      have inside := nearA move
      exact ⟨inside.self_of_nhds.2.1, inside⟩
    exact projected_regime_of W near

/-- The last pair of a pairing with an old operation. -/
theorem ClosedPairs.last_pair {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool} :
    ∀ {front last : Bool} {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, ClosedPairs p s front last xs ys strict → xs ≠ [] →
    ∃ (xs₁ : List (Position source (X.n+X.k))) (x : Position source (X.n+X.k))
      (ys₁ : List (Position source (D.n+D.k))) (y : Position source (D.n+D.k))
      (ys₂ : List (Position source (D.n+D.k))) (g : Retention x.before y.before) (t : ℕ → ℕ),
      xs = xs₁ ++ [x] ∧ ys = ys₁ ++ y :: ys₂ ∧ Closed g t strict ∧ g.FrontRoomAt flag.stored ∧
        p.StepVia s x y g t ∧
        (strict = true → x.before.d = y.before.d)
  | _, _, _, [], h, ne => by
    cases h
    exact absurd rfl ne
  | _, _, _, y :: ys, h, ne => by
    cases h with
    | @pair _ _ _ _ _ _ _ x _ xs _ g t cl rm _ _ st nm rest =>
      by_cases e : xs = []
      · subst e
        exact ⟨[], x, [], y, ys, g, t, rfl, rfl, cl, rm, st, nm⟩
      · obtain ⟨xs₁, x', ys₁, y', ys₂, g', t', hx, hy, cl', rm', st', nm'⟩ :=
          ClosedPairs.last_pair rest e
        exact ⟨x :: xs₁, x', y :: ys₁, y', ys₂, g', t', by rw [hx]; rfl, by rw [hy]; rfl,
          cl', rm', st', nm'⟩
    | quiet _ _ rest =>
      obtain ⟨xs₁, x', ys₁, y', ys₂, g', t', hx, hy, cl', rm', st', nm'⟩ :=
        ClosedPairs.last_pair rest ne
      exact ⟨xs₁, x', y :: ys₁, y', ys₂, g', t', hx, by rw [hy]; rfl, cl', rm', st', nm'⟩
    | frontAdjust _ rest =>
      obtain ⟨xs₁, x', ys₁, y', ys₂, g', t', hx, hy, cl', rm', st', nm'⟩ :=
        ClosedPairs.last_pair rest ne
      exact ⟨xs₁, x', y :: ys₁, y', ys₂, g', t', hx, by rw [hy]; rfl, cl', rm', st', nm'⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Admission passes through one paired operation: the comparison at the stage
before it admits every regime, and the old free room after the operation is
entered by the projected regimes.
Source: `03-separation.tex:78–112`, `04-calculus.tex:280–313,623–650,1107–1137`. -/
theorem admitsAll_step {flag : StoreFlag} (solved : SolvedRoomCofinal source)
    {U₀ U V₀ V₁ V : Endpoint source} {i j : Instruction}
    (stepU : ActualStep U₀ U i) (stepV : ActualStep V₀ V₁ j)
    (h₀ : V₀.Earlier V) (h₁ : V₁.Earlier V)
    (g₀ : Retention U₀ V₀) {t₀ : ℕ → ℕ} {strict : Bool} (cl : Closed g₀ t₀ strict) (adm : g₀.AdmitsAll)
    (q : Retention U V) (ins : q.sameInsertion g₀) (rel : g₀.step i j) (hkU : U₀.k = U.k) :
    q.AdmitsAll := by
  intro W
  obtain ⟨hk₀, fz⟩ := Endpoint.inputAt_free h₀
  have rp (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : ℕ) : (reindex W φ hφ).point a = W.point (φ a) := rfl
  have freeEq : ∀ (z : Space (V.n+V.k)) (l : Fin U₀.k),
      V₀.inputAt V h₀ z (Fin.natAdd V₀.n (g₀.free l)) =
        z (Fin.natAdd V.n (q.free (Fin.cast hkU l))) := by
    intro z l
    have hv := free_val g₀.free q.free ins.2.1 hkU hk₀ l
    have e : g₀.free l = Fin.cast hk₀.symm (q.free (Fin.cast hkU l)) := Fin.ext (by simp [hv])
    rw [e, fz]
  -- admission at the stage before the operation
  have before : ∀ᶠ a in atTop,
      (fun l => W.point a (Fin.natAdd V.n (q.free (Fin.cast hkU l)))) ∈ U₀.field.core.freeDomain := by
    apply eventually_of_subseq
    intro φ hφ
    obtain ⟨s, _, W₀, eq⟩ := h₀.regime_pullback (reindex W φ hφ)
    refine ⟨s, ?_⟩
    filter_upwards [adm W₀] with a ha
    rw [freeAdmitted_iff, eq] at ha
    simpa only [Function.comp_apply, rp, freeEq] using ha
  -- regimes of the old chart before the operation, projected from the new one
  have projected : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ R : PacketRegimeWitness U₀.field.core, ∀ a,
        (fun l => R.point a (Fin.natAdd U₀.n l)) =
          fun l => W.point (φ (ψ a)) (Fin.natAdd V.n (q.free (Fin.cast hkU l))) := by
    intro φ hφ
    obtain ⟨s, hs, W₀, eq⟩ := h₀.regime_pullback (reindex W φ hφ)
    obtain ⟨s', hs', R, eqR⟩ := Closed.projects cl adm W₀
    refine ⟨s ∘ s', hs.comp hs', R, fun a => ?_⟩
    funext l
    rw [eqR]
    simp only [Function.comp_apply, project, Fin.append_right]
    rw [eq]
    simp only [Function.comp_apply, rp, freeEq]
  simp only [freeAdmitted_iff]
  cases stepU with
  | absorb _ f adm' ok pos can =>
    apply eventually_of_subseq
    intro φ hφ
    obtain ⟨ψ, _, R, eqR⟩ := projected φ hφ
    refine ⟨ψ, ?_⟩
    have r := Stage.store_restriction U₀.slots U₀.anchors f ok U₀.history.ready can
    filter_upwards [restriction_eventually_mem r R] with a ha
    have free := ((Stage.store U₀.slots U₀.anchors f ok can 0).core.real_domain_product _).mp ha
    have e := eqR a
    exact e ▸ free.2
  | solve H idx reg ok s strict along =>
    apply eventually_of_subseq
    intro φ hφ
    obtain ⟨ψ, _, R, eqR⟩ := projected φ hφ
    refine ⟨ψ, ?_⟩
    filter_upwards [solved H idx reg ok R] with a ha
    have free := ((((Stage.solveWithRaws _ _ idx H.ready reg).get ok).scalar 0).core.real_domain_product
      _).mp ha
    have key : (fun l => eraseGraphState (R.point a) (Fin.natAdd _ l)) =
        fun l => W.point (φ (ψ a)) (Fin.natAdd V.n (q.free (Fin.cast hkU l))) := by
      funext l
      simp only [eraseGraphState, Fin.append_right]
      exact congrFun (eqR a) l
    exact (congrArg (· ∈ _) key).mp free.2
  | narrow _ O Wc cut points =>
    rcases rel with ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨U', W', U'', W'', h, hj, _, mf⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      try cases h
    obtain ⟨hk, room⟩ := narrow_free_room stepV hj
    obtain ⟨hk₁, fz₁⟩ := Endpoint.inputAt_free h₁
    refine Eventually.of_forall fun a => ?_
    have inside := room _ (h₁.inside (W.point a) (W.admissible a))
    have image := mf inside
    beta_reduce at image
    have same : ((fun j => V₁.inputAt V h₁ (W.point a) (Fin.natAdd V₁.n (Fin.cast hk.symm j))) ∘ g₀.free) =
        fun l => W.point a (Fin.natAdd V.n (q.free (Fin.cast hkU l))) := by
      funext l
      have hv := free_val g₀.free q.free ins.2.1 hkU hk₀ l
      have e : Fin.cast hk.symm (g₀.free l) = Fin.cast hk₁.symm (q.free (Fin.cast hkU l)) :=
        Fin.ext (by simp [hv])
      simp only [Function.comp_apply, e, fz₁]
    rw [same] at image
    exact image
  | move _ M ok points =>
    have hfd := (((M.calculate U₀.slots).get ok).property.2 0).1
    filter_upwards [before] with a ha
    exact (congrArg (_ ∈ ·) hfd).mpr ha
  | adjust _ offset small fixed ok =>
    filter_upwards [before] with a ha
    exact ha
  | select _ s grows =>
    filter_upwards [before] with a ha
    exact ha

/-- Every closed comparison, of either strength, admits every regime of its new chart.
Source: `03-separation.tex:78–112`, `04-calculus.tex:280–313,623–650,1107–1137`,
`05-elimination.tex:233–269`. -/
theorem Closed.admitsAll [flag : StoreFlag] (solved : SolvedRoomCofinal source) :
    ∀ (N : ℕ) {U V : Endpoint source} {g : Retention U V} {t : ℕ → ℕ} {strict : Bool},
      U.path.length ≤ N → Closed g t strict → g.AdmitsAll := by
  intro N
  induction N with
  | zero =>
    intro U V g t _ len cl
    have empty : U.path = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact admitsAll_front cl (by simp [Endpoint.instructions, empty])
  | succ N ih =>
    intro U V g t _ len cl
    by_cases empty : U.path = []
    · exact admitsAll_front cl (by simp [Endpoint.instructions, empty])
    cases cl with
    | unchanged _ => exact identity_admitsAll _
    | stage here pairs =>
      obtain ⟨xs₁, x, ys₁, y, ys₂, g₀, t₀, hx, hy, cl₀, _, st, _⟩ := pairs.last_pair empty
      have getx : U.path[xs₁.length]? = some x := by rw [hx]; simp
      have gety : V.path[ys₁.length]? = some y := by rw [hy]; simp
      have lenU : U.path.length = xs₁.length + 1 := by rw [hx]; simp
      have lenV : ys₁.length < V.path.length := by rw [hy]; simp
      have atx : U.atStep xs₁.length = x.before := by simp [Endpoint.atStep, getx]
      have aty : V.atStep ys₁.length = y.before := by simp [Endpoint.atStep, gety]
      have shorter : x.before.path.length ≤ N := by
        rw [← atx, U.atStep_path_length (by omega)]
        omega
      have adm₀ := ih shorter cl₀
      have readx : U.instructions[xs₁.length]? = some x.instruction := by
        rw [Endpoint.instructions, List.getElem?_map, getx]
        rfl
      have ready : V.instructions[ys₁.length]? = some y.instruction := by
        rw [Endpoint.instructions, List.getElem?_map, gety]
        rfl
      have stepU := U.each_actual xs₁.length x.instruction readx
      have lastU : U.atStep (xs₁.length + 1) = U := by
        rw [← lenU]
        exact U.atStep_length
      rw [atx, lastU] at stepU
      have stepV := V.each_actual ys₁.length y.instruction ready
      rw [aty] at stepV
      have memx : x ∈ U.path := List.mem_of_getElem? getx
      have memy : y ∈ V.path := List.mem_of_getElem? gety
      exact admitsAll_step solved stepU stepV (V.before_earlier memy) (V.atStep_earlier _) g₀ cl₀ adm₀
        g st.2.1 st.2.2.1 (Endpoint.inputAt_free (U.before_earlier memx)).choose

/-- Two closed starts of one strength compose. -/
theorem Closed.compose_closed [flag : StoreFlag] (solved : SolvedRoomCofinal source)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ} {strict : Bool}
    (first : p.Closed (flag := .keep) s strict) (second : q.Closed t strict) :
    (p.compose q).Closed (s ∘ t) strict :=
  Closed.compose (by
    intro _ _ _ p q _ here pairs
    exact (Closed.admitsAll solved _ le_rfl (.stage here pairs)).admitsThrough p) first second

#print axioms restriction_eventually_mem
#print axioms AdmitsAll.admitsThrough
#print axioms identity_admitsAll
#print axioms admitsAll_front
#print axioms Closed.projects
#print axioms ClosedPairs.last_pair
#print axioms admitsAll_step
#print axioms Closed.admitsAll
#print axioms Closed.compose_closed

end Retention

end Hilbert16.CleanRoom

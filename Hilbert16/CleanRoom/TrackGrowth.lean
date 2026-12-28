import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.LimitsAdmissible
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.RegionInside
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionSelect
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Growth and limits about points that track the anchors

A later chart may read an earlier one at points carried forward from the
earlier anchors rather than at the anchors themselves. Such points have
ordinary parts converging to the base and free parts approaching those of
the indexed anchors. About them, positive stored values grow with no loss, rooms pass to
restrictions, and the analytic arguments of a well-formed formula have
the limits they have along the anchors.
Source: `05-elimination.tex:319–332,387–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

section Tracks

variable {n k : ℕ}

variable {A : ℕ → Space (n + k)} {b : Space n} {t : ℕ → Space (n + k)} {s : ℕ → ℕ}

/-- A subsequence of the anchors tracks them. -/
theorem Tracks.self (hs : Tendsto s atTop atTop)
    (conv : Tendsto (fun a j => A a (Fin.castAdd k j)) atTop (𝓝 b)) : Tracks A b (A ∘ s) s :=
  ⟨hs, conv.comp hs, fun ε hε => Eventually.of_forall fun _ _ => by simpa using hε⟩

/-- Points near tracking points have ordinary parts near the base and
free parts near those of the tracked anchors. -/
theorem Tracks.near (h : Tracks A b t s) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in atTop, ∀ y : Space (n + k), dist y (t a) < r / 2 →
      (∀ j, dist (y (Fin.castAdd k j)) (b j) < r) ∧
      ∀ i, |y (Fin.natAdd n i) - A (s a) (Fin.natAdd n i)| ≤ dist y (t a) + 1 := by
  filter_upwards [h.2.1.eventually (ball_mem_nhds b (half_pos hr)), h.2.2 1 one_pos] with a ha hf y hy
  refine ⟨fun j => ?_, fun i => ?_⟩
  · have h1 : dist (y (Fin.castAdd k j)) (t a (Fin.castAdd k j)) ≤ dist y (t a) :=
      dist_le_pi_dist y (t a) _
    have h2 : dist (t a (Fin.castAdd k j)) (b j) < r / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist (fun j => t a (Fin.castAdd k j)) b j) (mem_ball.mp ha)
    calc dist (y (Fin.castAdd k j)) (b j)
        ≤ dist (y (Fin.castAdd k j)) (t a (Fin.castAdd k j)) +
            dist (t a (Fin.castAdd k j)) (b j) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt (h1.trans hy.le) h2
      _ = r := by ring
  · exact (abs_sub_le _ (t a (Fin.natAdd n i)) _).trans
      (add_le_add (abs_free_le y (t a) i) (hf i).le)

/-- Tracking points approach the tracked anchors. -/
theorem Tracks.tendsto_sub (h : Tracks A b t s)
    (conv : Tendsto (fun a j => A a (Fin.castAdd k j)) atTop (𝓝 b)) :
    Tendsto (fun a => t a - A (s a)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro l
  refine Fin.addCases (fun j => ?_) (fun i => ?_) l
  · have e1 := (tendsto_pi_nhds.1 h.2.1) j
    have e2 := (tendsto_pi_nhds.1 (conv.comp h.1)) j
    simpa using e1.sub e2
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.2.2 ε hε] with a ha
    simpa only [Pi.sub_apply, Pi.zero_apply, Real.dist_eq, sub_zero] using ha i

end Tracks

section Restriction

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The centers of the cut balls are in the domain along a tail. -/
theorem RoomIn.centers {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (h : RoomIn a ρ power slice U)
    (center : ∀ i, a i ∈ slice i) (positive : ∀ᶠ i in atTop, 0 < ρ i) :
    ∀ᶠ i in atTop, a i ∈ U := by
  obtain ⟨c, hc, ev⟩ := h
  filter_upwards [ev, positive] with i hi hp
  exact hi ⟨mem_ball_self (mul_pos hc (pow_pos hp _)), center i⟩

/-- A test valid along every regime also holds at tracking points
in the real domain. No convexity of the free domain is needed. -/
theorem Tracks.test {C : PacketCore T F n b} {B : PacketRegimeWitness C}
    {t : ℕ → Space (n + k)} {s : ℕ → ℕ} (h : Tracks B.point b t s)
    (inside : ∀ᶠ i in atTop, t i ∈ C.realDomain) (P : Space (n + k) → Prop)
    (pay : ∀ W : PacketRegimeWitness C, ∀ᶠ i in atTop, P (W.point i)) :
    ∀ᶠ i in atTop, P (t i) := by
  obtain ⟨r, hr, box⟩ := ordinary_free_box B P pay 1
  filter_upwards [inside, h.1.eventually box, h.near hr, h.2.2 1 one_pos] with i hi hb hn hf
  exact hb _ hi (hn _ (by simpa using half_pos hr)).1 fun j => (hf j).le

/-- A room about points that track the anchors of a packet is a room in
every restriction. -/
theorem RoomIn.of_restriction_tracking {C D : PacketCore T F n b} (R : PacketRestriction C D)
    (A : PacketRegimeWitness C) {t : ℕ → Space (n + k)} {s : ℕ → ℕ} (h : Tracks A.point b t s)
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn t ρ power slice C.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn t ρ power slice D.realDomain := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨r, hr, box⟩ := room_of_restriction R A 2
  have hc' : 0 < min c (min (r / 2) 1) := lt_min hc (lt_min (half_pos hr) one_pos)
  refine ⟨min c (min (r / 2) 1), hc', ?_⟩
  filter_upwards [ev, h.1.eventually box, h.near hr, unit] with i hi hb ho hu z hz
  have hpow : ρ i ^ power ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hpow0 : 0 ≤ ρ i ^ power := pow_nonneg hu.1 _
  have inC : z ∈ C.realDomain := hi (mem_region_of_le hpow0 (min_le_left _ _) hz)
  have hd : dist z (t i) < min (r / 2) 1 := by
    have h₀ := Metric.mem_ball.mp hz.1
    calc dist z (t i) < min c (min (r / 2) 1) * ρ i ^ power := h₀
      _ ≤ min c (min (r / 2) 1) := mul_le_of_le_one_right hc'.le hpow
      _ ≤ min (r / 2) 1 := min_le_right _ _
  obtain ⟨ord, fr⟩ := ho z (lt_of_lt_of_le hd (min_le_left _ _))
  have hz1 : dist z (t i) < 1 := lt_of_lt_of_le hd (min_le_right _ _)
  exact hb z inC ord fun j => (fr j).trans (by linarith)

end Restriction

namespace StageHistory

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- A positive formula grows with no loss on cut balls about points that
track the anchors, inside its room. -/
theorem growIn_value_tracking (H : StageHistory source Y B) (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (order : ℕ) {t : ℕ → Space (N + K)} {s : ℕ → ℕ} (h : Tracks B.point c t s)
    {ρ : ℕ → ℝ} {power : ℕ}
    (lim : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    (slice : ℕ → Set (Space (N + K)))
    (room : RoomIn t ρ power slice ((H.packet f).get ok).core.realDomain) :
    GrowIn t ρ power slice order 0 (fun _ => H.value f) := by
  obtain ⟨c₀, hc₀, hroom⟩ := room
  obtain ⟨r, D, hr, hD, near⟩ := H.jets_near f ok pos order 2
  let c' := min c₀ (min 1 (r / 2))
  have hc' : 0 < c' := lt_min hc₀ (lt_min one_pos (by positivity))
  refine ⟨c', D, hc', hD, ?_⟩
  have unit : ∀ᶠ a in atTop, ρ a ≤ 1 := lim.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [h.1.eventually near, hroom, h.near hr, unit, positive]
    with a hnear hroom' hb hunit hρ x hx
  have hρp : ρ a ^ power ≤ 1 := pow_le_one₀ hρ.le hunit
  have hdist : dist x (t a) < c' * ρ a ^ power := hx.1
  have hc'le : c' * ρ a ^ power ≤ c' := mul_le_of_le_one_right hc'.le hρp
  have hd : dist x (t a) < c' := lt_of_lt_of_le hdist hc'le
  have inRoom : x ∈ ((H.packet f).get ok).core.realDomain :=
    hroom' ⟨ball_sub_of_le (pow_nonneg hρ.le _) (min_le_left _ _) hx.1, hx.2⟩
  have h1 : c' ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : c' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ordNear, fr⟩ := hb x (lt_of_lt_of_le hd h1)
  refine ⟨(H.analytic_on_room f ok x inRoom).contDiffAt, fun j hj => ?_⟩
  rw [pow_zero, mul_one]
  exact hnear x inRoom ordNear (fun i => (fr i).trans (by linarith)) j hj

/-- A positive formula has the same limit at tracking points as at the
tracked anchors. -/
theorem tendsto_value_tracking (H : StageHistory source Y B) (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (restrict : PacketRestriction (Y 0).core ((H.packet f).get ok).core)
    {t : ℕ → Space (N + K)} {s : ℕ → ℕ} (h : Tracks B.point c t s) {w : ℝ}
    (inside : ∀ᶠ a in atTop, t a ∈ (Y 0).core.realDomain)
    (lim : Tendsto (fun a => H.value f (B.point (s a))) atTop (𝓝 w)) :
    Tendsto (fun a => H.value f (t a)) atTop (𝓝 w) := by
  obtain ⟨L⟩ := H.formula_limit f ok pos
  let Q := (H.packet f).get ok
  let z := (Germ.value ((Q.core.tree.array true).coeff 0 : Germ (𝓝 c) ℂ)).re
  have every (W : PacketRegimeWitness (Y 0).core) :
      Tendsto (fun a => H.value f (W.point a)) atTop (𝓝 z) := by
    have conv := limit_at_anchors (P := Y 0) (A := W) restrict L true
    refine ((Complex.continuous_re.tendsto _).comp conv).congr' ?_
    filter_upwards [packetRestriction_eventually_mem_regime restrict W
      (PacketRequest.nonempty M N K c).some] with a ha
    exact (H.packet_result f (Option.some_get ok).symm).2.2.1 ha
  have eq : w = z := tendsto_nhds_unique lim ((every B).comp h.1)
  rw [eq]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact h.test inside (fun x => dist (H.value f x) z < ε)
    fun W => Metric.tendsto_nhds.mp (every W) ε hε

/-- The analytic arguments of a well-formed formula converge at points
that track the anchors to the limits along the anchors, and grow with no
loss on the rooms about those points. -/
theorem limitsIn_tracking_of_wellFormed (H : StageHistory source Y B)
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {t : ℕ → Space (N + K)} {s : ℕ → ℕ} (h : Tracks B.point c t s)
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (N + K))}
    (lim : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (room : RoomIn t ρ power slice (Y 0).core.realDomain) (center : ∀ i, t i ∈ slice i) :
    ∀ f : PacketFormula (d + 1) N M K, Stage.wellFormed Y B f →
      PacketFormula.LimitsIn t ρ power slice (fun _ i => (Y i).value)
        (fun _ => (Y 0).scale) f
  | .base _, _ => trivial
  | .ordinary _, _ => trivial
  | .const _, _ => trivial
  | .monomial _, _ => trivial
  | .add f g, hw => ⟨limitsIn_tracking_of_wellFormed H closure h lim positive unit room center f hw.1,
      limitsIn_tracking_of_wellFormed H closure h lim positive unit room center g hw.2⟩
  | .mul f g, hw => ⟨limitsIn_tracking_of_wellFormed H closure h lim positive unit room center f hw.1,
      limitsIn_tracking_of_wellFormed H closure h lim positive unit room center g hw.2⟩
  | .deriv _ f, hw => limitsIn_tracking_of_wellFormed H closure h lim positive unit room center f hw
  | .freeDeriv _ f, hw => limitsIn_tracking_of_wellFormed H closure h lim positive unit room center f hw
  | .analytic s' G U args, ⟨hU, hG, _, hargs, bounded, z, hz, hlim⟩ => by
    obtain ⟨hre, hv⟩ := real_limit hlim
    refine ⟨fun l => limitsIn_tracking_of_wellFormed H closure h lim positive unit room center (args l)
      (hargs l), hU, hG, fun l => (z l).re, ?_, ?_, fun l => ?_⟩
    · show (fun l => (((z l).re : ℝ) : ℂ)) ∈ U
      rw [hre]
      exact hz
    · rw [tendsto_pi_nhds]
      intro l
      obtain ⟨ok, result, -⟩ := closure (args l) (hargs l)
      have pos := result.2.2.2 (bounded l)
      exact H.tendsto_value_tracking (args l) ok pos result.1 h (room.centers center positive)
        ((tendsto_pi_nhds.1 (hv.comp h.1)) l)
    · obtain ⟨ok, result, -⟩ := closure (args l) (hargs l)
      have pos := result.2.2.2 (bounded l)
      have roomf := RoomIn.of_restriction_tracking result.1 B h room unit
      exact H.growIn_value_tracking (args l) ok pos 1 h lim positive slice roomf

variable {n' k' k₀ : ℕ} {σ : Fin N → Fin n'} {τF : Fin K → Fin k'}

/-- Read through a selection of the common inputs of a later chart whose
anchors select points that track the anchors, a well-formed formula stays
inside the domains of its analytic operations on small frozen regions. -/
theorem insideIn_select_tracking (H : StageHistory source Y B)
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    (freeJ : Fin k₀ → Fin K) (freeW : Fin k₀ → Fin k') (hfree : ∀ j, τF (freeJ j) = freeW j)
    {a : ℕ → Space (n' + k')} {t : ℕ → Space (N + K)} {s : ℕ → ℕ} (h : Tracks B.point c t s)
    (anchor : ∀ᶠ i in atTop, select σ τF (a i) = t i)
    {ρ : ℕ → ℝ} {power : ℕ} (one : 1 ≤ power)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn a ρ power (frozenSlice freeW a) (select σ τF ⁻¹' (Y 0).core.realDomain))
    (f : PacketFormula (d + 1) N M K) (wf : Stage.wellFormed Y B f) :
    PacketFormula.InsideIn a ρ power (frozenSlice freeW a)
      (fun _ i => (Y i).value ∘ select σ τF) (fun _ => (Y 0).scale ∘ select σ τF)
      (f.map id σ τF id) := by
  have positive : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have roomJ : RoomIn t ρ power (frozenSlice freeJ t) (Y 0).core.realDomain :=
    RoomIn.of_select hσ hτ freeJ freeW hfree anchor room
  have limJ := limitsIn_tracking_of_wellFormed H closure h lim positive unit' roomJ
    (frozenSlice_anchor _ _) f wf
  have maps := MapsRegions.select_frozen (ρ := ρ) (power := power) freeJ freeW hfree anchor
  have limW := PacketFormula.LimitsIn.select hσ hτ anchor maps unit f limJ
  exact PacketFormula.InsideIn.of_limitsIn (frozenSlice_convex freeW a)
    (Eventually.of_forall fun i => frozenSlice_anchor freeW a i) one lim unit _ limW

end StageHistory

#print axioms Tracks.test
#print axioms RoomIn.centers
#print axioms Tracks.near
#print axioms Tracks.tendsto_sub
#print axioms RoomIn.of_restriction_tracking
#print axioms StageHistory.growIn_value_tracking
#print axioms StageHistory.tendsto_value_tracking
#print axioms StageHistory.limitsIn_tracking_of_wellFormed
#print axioms StageHistory.insideIn_select_tracking

end Hilbert16.CleanRoom

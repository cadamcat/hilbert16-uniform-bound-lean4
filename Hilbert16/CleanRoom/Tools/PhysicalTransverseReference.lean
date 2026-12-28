import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Restoring a transverse coordinate at the completed physical reference -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Retention.project_update {U V : Endpoint source} (p : Retention U V)
    (x : Space (V.n+V.k)) (j : Fin (U.n+U.k)) (w : ℝ) :
    p.project (Function.update x (p.position j) w) = Function.update (p.project x) j w := by
  rw [p.project_eq]
  funext i
  simp only [coordinateSelector_apply]
  by_cases eq : i = j
  · subst i
    simp
  · rw [Function.update_of_ne (fun h => eq (p.position_injective h)),Function.update_of_ne eq]
    rfl

/-- Tracking points on an arbitrary selected clock admit an actual
regime on a further common selection. -/
theorem Tracks.select_on_clock {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
    {C : PacketCore Tag G N c} {B : PacketRegimeWitness C}
    {x : ℕ → Space (N+K)} {s : ℕ → ℕ} (hs : StrictMono s)
    (track : Tracks B.point c x s) (inside : ∀ᶠ i in atTop, x i ∈ C.realDomain)
    {p : ℕ → Prop} (condition : ∀ᶠ i in atTop, p i) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ RegimeAt C (x ∘ t) ∧ ∀ i, p (t i) := by
  have tr : Tracks (reindex B s hs).point c x id :=
    ⟨tendsto_id,track.2.1,track.2.2⟩
  exact tr.select_regime inside condition

theorem Tracks.change_clock {N K : ℕ} {c : Space N}
    {B x : ℕ → Space (N+K)} {s t : ℕ → ℕ}
    (track : Tracks B c x s) (clock : s =ᶠ[atTop] t) : Tracks B c x t := by
  refine ⟨track.1.congr' clock,track.2.1,fun ε he => ?_⟩
  filter_upwards [track.2.2 ε he,clock] with i hi eq
  simpa only [← eq] using hi

theorem Tracks.selected {N K : ℕ} {c : Space N}
    {B x : ℕ → Space (N+K)} {s t : ℕ → ℕ}
    (track : Tracks B c x s) (ht : StrictMono t) : Tracks B c (x ∘ t) (s ∘ t) :=
  ⟨track.1.comp ht.tendsto_atTop,track.2.1.comp ht.tendsto_atTop,
    fun ε he => ht.tendsto_atTop.eventually (track.2.2 ε he)⟩

namespace Endpoint

variable {U E : Endpoint source}

/-- Restoring one ordinary coordinate with its actual vanishing
physical value keeps all free inputs of the completed pullback.
In particular its original free inputs remain fixed at the actual
earlier clock, and the altered points belong to the real room
eventually. -/
theorem Earlier.transverse_reference (h : U.Earlier E)
    (j : Fin U.n) (zero : U.b j = 0)
    (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0)) :
    let y := fun a => Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k j) (w a)
    Tracks U.anchors.point U.b y (U.indexAt E h) ∧
    (∀ᶠ a in atTop, y a ∈ U.field.core.realDomain) ∧
    ∀ a i, y a (Fin.natAdd U.n (U.oldFree i)) =
      U.anchors.point (U.indexAt E h a) (Fin.natAdd U.n (U.oldFree i)) := by
  dsimp only
  let y := fun a => Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k j) (w a)
  have old := h.tracks_anchors
  have free (a : ℕ) (i : Fin U.k) : y a (Fin.natAdd U.n i) =
      U.inputAt E h (E.anchors.point a) (Fin.natAdd U.n i) := by
    apply Function.update_of_ne
    intro eq
    have read := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Fin.val_castAdd] at read
    have := j.isLt
    omega
  have ord : Tendsto (fun a i => y a (Fin.castAdd U.k i)) atTop (𝓝 U.b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases same : i = j
    · subst i
      simpa only [y,Function.update_self,zero] using small
    · have eq (a : ℕ) : y a (Fin.castAdd U.k i) =
          U.inputAt E h (E.anchors.point a) (Fin.castAdd U.k i) :=
        Function.update_of_ne (show Fin.castAdd U.k i ≠ Fin.castAdd U.k j from
          fun e => same (Fin.ext (congrArg (fun z : Fin (U.n+U.k) => z.val) e))) _ _
      simpa only [eq,Function.comp_apply] using (tendsto_pi_nhds.mp old.2.1 i)
  have track : Tracks U.anchors.point U.b y (U.indexAt E h) := by
    refine ⟨old.1,ord,fun ε he => ?_⟩
    filter_upwards [old.2.2 ε he] with a ha i
    change |y a (Fin.natAdd U.n i) - U.anchors.point (U.indexAt E h a) (Fin.natAdd U.n i)| < ε
    rw [free]
    exact ha i
  refine ⟨track,?_,fun a i => (free a _).trans (h.transported_fixed a i)⟩
  filter_upwards [ord.eventually (U.field.core.ordinaryDomain_open.mem_nhds U.field.core.ordinary_contains)] with a ha
  have inside := (U.field.core.real_domain_product _).mp (h.inside _ (E.anchors.admissible a))
  apply (U.field.core.real_domain_product _).mpr
  refine ⟨ha,?_⟩
  have eq : U.field.freeInput (y a) = U.field.freeInput (U.inputAt E h (E.anchors.point a)) := funext (free a)
  change U.field.freeInput (y a) ∈ U.field.core.freeDomain
  rw [eq]
  exact inside.2

end Endpoint

#print axioms Retention.project_update
#print axioms Tracks.select_on_clock
#print axioms Tracks.change_clock
#print axioms Tracks.selected
#print axioms Endpoint.Earlier.transverse_reference

end Hilbert16.CleanRoom

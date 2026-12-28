import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.FormalArray
/-!
# Actual packet realizations

The raw atlas, its lifted logarithms and its cutoff rules precede all tests.
Terminal germs have holomorphic representatives near the ordinary germ point.
Different finite requests evaluate those same local functions and joins.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A selected representative at one independent-coordinate point. -/
structure RepresentativeAt {Tag : Type} {n : ℕ} (g : LiftedFunction Tag n)
    (lift : Tag) (x : ComplexSpace n) where
  representative : g.Representative
  contains : x ∈ g.domain representative
  same_lift : g.tag representative = lift

def RepresentativeAt.value {Tag : Type} {n : ℕ} {g : LiftedFunction Tag n}
    {lift : Tag} {x : ComplexSpace n} (r : RepresentativeAt g lift x) : ℂ :=
  g.value r.representative x

/-- A holomorphic representative of a complex-valued ordinary analytic coefficient. -/
structure OrdinaryCoefficient (n : ℕ) (b : Space n) (c : ComplexOrdinaryGerm b) where
  domain : Set (ComplexSpace n)
  domain_open : IsOpen domain
  contains_germ : (fun j => (b j : ℂ)) ∈ domain
  value : ComplexSpace n → ℂ
  analytic : AnalyticOnNhd ℂ value domain
  coefficient_germ : ((fun t : Space n => value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
    (c : Germ (𝓝 b) ℂ)

/-- Fixed local data for one packet, before any test or finite truncation.
Every zero subtree still has raw functions at all its prefixes.
Source: 03-separation.tex:62–112; 04-calculus.tex:90–158. -/
structure PacketAtlas (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) where
  tree : PacketTree m n b
  raw : Bool → PacketLabel m → LiftedFunction Tag (n + k)
  raw_independent : ∀ sign α,
    (raw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val
  central : LiftedFunction Tag (n + k)
  central_holomorphic : ∀ r, AnalyticOnNhd ℂ (central.value r) (central.domain r)
  root_coverage : ∀ sign r x, x ∈ (raw sign (PacketLabel.root m)).domain r →
    Nonempty (RepresentativeAt central ((raw sign (PacketLabel.root m)).tag r) x)
  root_identity : ∀ sign lift x
    (r : RepresentativeAt (raw sign (PacketLabel.root m)) lift x)
    (s : RepresentativeAt central lift x), r.value = s.value
  coefficient : ∀ sign ν, OrdinaryCoefficient n b
    ((tree.array sign).coeff (exponentOfCoordinates m ν))
  terminal_identity : ∀ sign ν r x,
    x ∈ (raw sign (PacketLabel.leaf m ν)).domain r →
    (fun j => x (Fin.castAdd k j)) ∈ (coefficient sign ν).domain →
      (raw sign (PacketLabel.leaf m ν)).value r x =
        (coefficient sign ν).value (fun j => x (Fin.castAdd k j))
  absent_raw : ∀ sign (j : Fin m) (α : Space j.val) a,
    a ∉ tree.children sign j α → ∀ r x,
      x ∈ (raw sign (PacketLabel.child j α a)).domain r →
      (raw sign (PacketLabel.child j α a)).value r x = 0
/-- A packet and the compatible positive background packets. The zero-prefix
background raw functions are the actual current band backgrounds.
Source: 04-calculus.tex:141–158. -/
structure PacketCore (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) extends PacketAtlas Tag F n b where
  PrimitiveLift : Type
  primitiveLift : Tag → PrimitiveLift
  backgroundAtlas : Fin m → PacketAtlas Tag F n b
  background_positive : ∀ l, (backgroundAtlas l).tree.array.IsPositive
  background_nonnegative_children : ∀ l sign (j : Fin m) a,
    a ∈ (backgroundAtlas l).tree.children sign j 0 → 0 ≤ a
  background : Bool → Fin m → Fin m → LiftedFunction Tag (n + k)
  background_raw_identity : ∀ sign (j : Fin m) l,
    background sign j l = (backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩
  background_independent : ∀ sign j l,
    (background sign j l).IndependentBefore (fun l => (F.freeNode l).val) j.val
  logarithm : Bool → Fin m → Fin m → LiftedFunction Tag (n + k)
  flag_identity : ∀ sign j lift x
    (L : ∀ i, RepresentativeAt (logarithm sign j i) lift x)
    (B : ∀ i, RepresentativeAt (background sign j i) lift x),
    (∀ l, Complex.exp (L (F.freeNode l)).value = x (Fin.natAdd n l)) ∧
      ∀ i, i ∉ Set.range F.freeNode →
        (L i).value = ∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l).value + (B i).value
  firstBand : Fin m
  firstBand_zero : firstBand.val = 0
  realDomain : Set (Space (n + k))
  realDomain_open : IsOpen realDomain
  ordinaryDomain : Set (Space n)
  ordinaryDomain_open : IsOpen ordinaryDomain
  ordinary_contains : b ∈ ordinaryDomain
  freeDomain : Set (Space k)
  freeDomain_open : IsOpen freeDomain
  real_domain_product : ∀ x, x ∈ realDomain ↔
    (fun j => x (Fin.castAdd k j)) ∈ ordinaryDomain ∧
      (fun j => x (Fin.natAdd n j)) ∈ freeDomain
  realLift : Space (n + k) → Tag
  realLift_locally_fixed : ∀ x ∈ realDomain, ∃ U : Set (Space (n + k)),
    IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ realDomain ∧ realLift y = realLift x
  realCentral : ∀ x ∈ realDomain,
    RepresentativeAt central (realLift x) (fun j => (x j : ℂ))
  realRawRoot : ∀ sign x, x ∈ realDomain →
    Nonempty (RepresentativeAt (raw sign (PacketLabel.root m)) (realLift x)
      (fun j => (x j : ℂ)))
  realFunction : Space (n + k) → ℂ
  realFunction_analytic : AnalyticOnNhd ℝ realFunction realDomain
  realFunction_identity : ∀ x hx, (realCentral x hx).value = realFunction x
  realLogarithm : ∀ x ∈ realDomain, ∀ i,
    RepresentativeAt (logarithm true firstBand i) (realLift x) (fun j => (x j : ℂ))
  realBackground : ∀ x ∈ realDomain, ∀ i,
    RepresentativeAt (background true firstBand i) (realLift x) (fun j => (x j : ℂ))
  realScaleFunction : Space (n + k) → Space m
  realScale_analytic : AnalyticOnNhd ℝ realScaleFunction realDomain
  realScale_identity : ∀ x hx i,
    realScaleFunction x i = Real.exp (realLogarithm x hx i).value.re
  realBackgroundFunction : Space (n + k) → Space m
  realBackground_analytic : AnalyticOnNhd ℝ realBackgroundFunction realDomain
  realBackground_identity : ∀ x hx i,
    (realBackground x hx i).value = (realBackgroundFunction x i : ℂ)
  real_logarithm_values : ∀ x hx i, (realLogarithm x hx i).value.im = 0
  real_background_values : ∀ x hx i, (realBackground x hx i).value.im = 0
  real_background_bounded : ∃ M : ℝ, 0 < M ∧ ∀ x hx,
    ∀ i, ‖(realBackground x hx i).value‖ ≤ M
  Cutoff : Type
  cutoff : Cutoff → LiftedFunction Tag (n + k)
  cutoff_real : ∀ c r x, x ∈ (cutoff c).domain r →
    ((cutoff c).value r x).im = 0 ∧
      0 ≤ ((cutoff c).value r x).re ∧ ((cutoff c).value r x).re ≤ 1
  /-- The ordinary domains that evaluating a transition of a request uses on this core beyond the
  coefficient domains of its own window children (which `OrdinaryRoomFits` tests by label): a
  composite core lists the coefficient domains of the base terminal labels that the base demand of
  the transition generates, the requirements that demand adds, and the base core's own lists of the
  base items of that demand. A core that evaluates only its own coefficients lists none.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
  transitionDomains : TransitionRequest m → List (Set (ComplexSpace n)) := fun _ => []
  /-- The ordinary domains that evaluating a label pair of a request uses on this core beyond its
  own coefficient domains, as for `transitionDomains`.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
  labelDomains : Bool × PacketLabel m → List (Set (ComplexSpace n)) := fun _ => []
  /-- The ordinary domains that evaluating a domain use of a request uses on this core beyond its
  own coefficient domains, as for `transitionDomains`.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
  useDomains : PacketDomainUse m → List (Set (ComplexSpace n)) := fun _ => []
  /-- Every listed domain of a transition is a neighbourhood of the ordinary germ point (a base
  coefficient domain or requirement), so a room can be chosen inside finitely many of them.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
  transitionDomains_nhds : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
    U ∈ transitionDomains t → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intros; simp_all
  /-- Every listed domain of a label pair is a neighbourhood of the ordinary germ point.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
  labelDomains_nhds : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
    U ∈ labelDomains x → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intros; simp_all
  /-- Every listed domain of a domain use is a neighbourhood of the ordinary germ point.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
  useDomains_nhds : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
    U ∈ useDomains u → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intros; simp_all
  /-- Every listed domain of a transition is open (an argument domain of an analytic coefficient,
  a ball, or a requirement), so compact rooms with positive distance can be chosen inside them.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
  transitionDomains_open : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
    U ∈ transitionDomains t → IsOpen U := by
    intros; simp_all
  /-- Every listed domain of a label pair is open.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
  labelDomains_open : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
    U ∈ labelDomains x → IsOpen U := by
    intros; simp_all
  /-- Every listed domain of a domain use is open.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
  useDomains_open : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
    U ∈ useDomains u → IsOpen U := by
    intros; simp_all
  /-- A larger budget at the same sign, band and prefix lists every domain of the smaller one (the
  window of children below the budget grows with it).
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
  transitionDomains_budget : ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)),
    t.budget ≤ B → U ∈ transitionDomains t → U ∈ transitionDomains { t with budget := B } := by
    intros; simp_all

/-- A raw label is read on its own band or on its parent's owning fringe.
Terminal coefficients may occur at any owner.
Source: 04-calculus.tex:95–109,128–133,141–158,1068–1076. -/
def PacketDomainUse.Owned {m : ℕ} (v : PacketDomainUse m) : Prop :=
  v.owner.val = v.label.1.val ∨
    (v.owner.val + 1 = v.label.1.val ∧ v.region = .fringe) ∨ v.label.1.val = m

/-- A main raw is prepared either as a listed label or for an owned use.
Its pointwise demand retains the region of that use.
Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:101–109,291–304. -/
def PacketRequest.RequestedMainLabel {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) : Prop :=
  (sign, α) ∈ R.labels ∨
    ∃ v ∈ R.domainUses, v.backgroundNode = none ∧ v.sign = sign ∧ v.label = α ∧ v.Owned

namespace PacketTest

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- The geometric region of one use, up to and including the polynomial
side in the band case. The larger angular room is used for the geometry.
Source: 02-flags.tex:581–612, 03-separation.tex:115–147, 04-calculus.tex:569–586. -/
def ownerRegion (T : PacketTest F n b R) (sign : Bool) (j : Fin m) :
    PacketRegion → Set ℂ
  | .band => (T.geometry.room sign j).belowSide
  | .collar => (T.geometry.room sign j).collar
  | .fringe => (T.geometry.room sign j).fringe

/-- Owner regions lie in their room.
See 03-separation.tex:115–147 and 04-calculus.tex:46–53,95–109,569–586. -/
theorem ownerRegion_subset_domain (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    (r : PacketRegion) : T.ownerRegion sign j r ⊆ (T.geometry.room sign j).domain := by
  cases r
  · exact BandRoom.belowSide_subset_domain _
  · exact fun _ hz => hz.1
  · exact fun _ hz => hz.1

/-- The comparison is made at the time used, starting at the prescribed
backstep of the actual working request.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
def InWindow (T : PacketTest F n b R) (H : RateThreshold m) (u : ℝ) : Prop :=
  T.workingAnchor - R.backstep ≤ u ∧ H.Ready T.path u

/-- A point of a requested band, collar or fringe in the working window.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,197–205,632–652. -/
def admittedRegion (T : PacketTest F n b R) (H : RateThreshold m)
    (sign : Bool) (j : Fin m) (region : PacketRegion) : Set ℂ :=
  {z ∈ T.ownerRegion sign j region | T.InWindow H z.re}

/-- Admitted points lie in their room.
See 03-separation.tex:115–147 and 04-calculus.tex:46–53,95–109,569–586. -/
theorem admittedRegion_subset_domain (T : PacketTest F n b R) (H : RateThreshold m)
    (sign : Bool) (j : Fin m) (r : PacketRegion) :
    T.admittedRegion H sign j r ⊆ (T.geometry.room sign j).domain :=
  fun _ hz => T.ownerRegion_subset_domain sign j r hz.1

/-- Admitted points pass to a test whose owner region contains the given one, whose window starts
no later and whose threshold is ready whenever the given one is.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77. -/
theorem admittedRegion_mono {R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} {H H' : RateThreshold m} {sign : Bool} {j : Fin m}
    {r : PacketRegion} (hown : U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (hstart : T.workingAnchor - R.backstep ≤ U.workingAnchor - R'.backstep)
    (hready : ∀ u, H'.Ready U.path u → H.Ready T.path u) :
    U.admittedRegion H' sign j r ⊆ T.admittedRegion H sign j r :=
  fun _ hz => ⟨hown hz.1, hstart.trans hz.2.1, hready _ hz.2.2⟩

/-- The comparisons of `H` together with the start of the working window of `T`, read on the
anchor clock of its path. An evaluation copied to a test whose window may start earlier keeps
its demands from this start on.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
def windowThreshold (T : PacketTest F n b R) (H : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons ++ [(.sinceAnchor, T.workingAnchor - R.backstep - T.path.anchor)]⟩

/-- The additional clock comparison puts the time inside the original interval.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
theorem inWindow_of_windowThreshold {T : PacketTest F n b R} {H : RateThreshold m} {u : ℝ}
    (h : (T.windowThreshold H).Ready T.path u) : T.InWindow H u := by
  refine ⟨?_, fun e he => h e (List.mem_append_left _ he)⟩
  have hc := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp only [RateExpression.eval] at hc
  linarith

/-- The original comparisons and the fixed clock lower bound hold eventually on the path.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
theorem windowThreshold_eventually {T : PacketTest F n b R} {H : RateThreshold m}
    (h : ∀ᶠ u in atTop, H.Ready T.path u) :
    ∀ᶠ u in atTop, (T.windowThreshold H).Ready T.path u := by
  filter_upwards [h, eventually_ge_atTop (T.workingAnchor - R.backstep)] with u hu hu'
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hu e he
  · rw [List.mem_singleton] at he
    subst he
    simp only [RateExpression.eval]
    linarith

/-- On the same path, a smaller owner region at the extended comparisons is admitted for the
original test. Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77. -/
theorem admittedRegion_windowThreshold {R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} {H : RateThreshold m} {sign : Bool} {j : Fin m}
    {r : PacketRegion} (hp : U.path = T.path)
    (hown : U.ownerRegion sign j r ⊆ T.ownerRegion sign j r) :
    U.admittedRegion (T.windowThreshold H) sign j r ⊆ T.admittedRegion H sign j r := by
  intro z hz
  have hready := hz.2.2
  rw [hp] at hready
  exact ⟨hown hz.1, inWindow_of_windowThreshold hready⟩


/-- Main labels used at one point of the selected regions. A separate
finite demand may name the tail labels evaluated on this same test.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,128–133,356–402. -/
def MainDemandAt (T : PacketTest F n b R) (S : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  (∃ (j : Fin m) (p : Space j.val), α = ⟨j.castSucc, p⟩ ∧ (sign, α) ∈ S.labels ∧
    z ∈ T.ownerRegion sign j .band) ∨
  ∃ v ∈ S.domainUses, v.backgroundNode = none ∧ v.sign = sign ∧ v.label = α ∧ v.Owned ∧
    z ∈ T.ownerRegion v.sign v.owner v.region

/-- The paid part of the main raw's band where that raw is used,
including an admitted preceding fringe.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,456–489. -/
def mainRegion (T : PacketTest F n b R) (S : PacketRequest m n k b) (H : RateThreshold m)
    (sign : Bool) (j : Fin m) (α : Space j.val) : Set ℂ :=
  {z ∈ T.admittedRegion H sign j .band | T.MainDemandAt S sign ⟨j.castSucc, α⟩ z}

/-- Cutoff factors include the main raws at their occurrences and the
listed terminal coefficients on their evaluation domains.
Source: 03-separation.tex:132–147,187–190 and 04-calculus.tex:95–109,407–415. -/
def MainLossDemandAt (T : PacketTest F n b R) (S : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  T.MainDemandAt S sign α z ∨ (α.1.val = m ∧ (sign, α) ∈ S.labels)

/-- Main demands pass to a test whose owner regions contain the given ones.
See 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem mainDemandAt_mono {R' S : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'}
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : U.MainDemandAt S sign α z) :
    T.MainDemandAt S sign α z := by
  unfold PacketTest.MainDemandAt at h ⊢
  rcases h with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hb, hs, hl, ho, hz⟩
  · exact Or.inl ⟨j, p, hα, hl, hown _ _ _ hz⟩
  · exact Or.inr ⟨v, hv, hb, hs, hl, ho, hown _ _ _ hz⟩

/-- Main regions pass to a test with larger owner regions, an earlier window and a weaker
threshold.
See 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem mainRegion_mono {R' S : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} {H H' : RateThreshold m} {sign : Bool} {j : Fin m}
    {α : Space j.val} (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (hstart : T.workingAnchor - R.backstep ≤ U.workingAnchor - R'.backstep)
    (hready : ∀ u, H'.Ready U.path u → H.Ready T.path u) :
    U.mainRegion S H' sign j α ⊆ T.mainRegion S H sign j α :=
  fun _ hz => ⟨admittedRegion_mono (hown _ _ _) hstart hready hz.1, mainDemandAt_mono hown hz.2⟩

/-- Loss demands pass to a test whose owner regions contain the given ones.
See 03-separation.tex:91–147 and 04-calculus.tex:95–109,407–429. -/
theorem mainLossDemandAt_mono {R' S : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'}
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : U.MainLossDemandAt S sign α z) :
    T.MainLossDemandAt S sign α z := by
  unfold PacketTest.MainLossDemandAt at h ⊢
  exact h.imp (mainDemandAt_mono hown) id

/-- A main demand is a requested main label.
See 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem MainDemandAt.requestedMainLabel {S : PacketRequest m n k b} {T : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt S sign α z) :
    S.RequestedMainLabel sign α := by
  rcases h with ⟨_, _, _, hl, _⟩ | ⟨v, hv, hb, hs, hlab, ho, _⟩
  · exact Or.inl hl
  · exact Or.inr ⟨v, hv, hb, hs, hlab, ho⟩

/-- A main loss demand is a requested main label.
See 03-separation.tex:91–147 and 04-calculus.tex:95–109,407–429. -/
theorem MainLossDemandAt.requestedMainLabel {S : PacketRequest m n k b}
    {T : PacketTest F n b R} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (h : T.MainLossDemandAt S sign α z) : S.RequestedMainLabel sign α := by
  rcases h with h | ⟨_, hl⟩
  · exact MainDemandAt.requestedMainLabel h
  · exact Or.inl hl

/-- At each time admitted by the family, all requested representatives
are available on their named regions, including the background uses.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
def CoverAt (T : PacketTest F n b R) (domain : Bool → PacketLabel m → Set ℂ)
    (background : Fin m → Bool → PacketLabel m → Set ℂ) (z : ℂ) : Prop :=
  (∀ sign α, T.MainDemandAt R sign α z → z ∈ domain sign α) ∧
  ∀ v ∈ R.domainUses, ∀ l, v.backgroundNode = some l → v.Owned →
    z ∈ T.ownerRegion v.sign v.owner v.region → z ∈ background l v.sign v.label

/-- Coverage passes to a test of the same request with smaller owner regions.
See 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem coverAt_mono {T U : PacketTest F n b R}
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {domain : Bool → PacketLabel m → Set ℂ} {background : Fin m → Bool → PacketLabel m → Set ℂ}
    {z : ℂ} (h : T.CoverAt domain background z) : U.CoverAt domain background z :=
  ⟨fun sign α hd => h.1 sign α (mainDemandAt_mono hown hd),
    fun v hv l hl ho hz => h.2 v hv l hl ho (hown _ _ _ hz)⟩

end PacketTest

/-- A request's evaluation of the previously fixed raw atlas.
The current extracted shifts use the background of their own band.
Source: 03-separation.tex:106–109,132–147; 04-calculus.tex:141–173. -/
structure PacketEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) where
  domain : Bool → PacketLabel m → Set ℂ
  domain_open : ∀ sign α, IsOpen (domain sign α)
  raw : ∀ sign α, LiftedEvaluation (C.raw sign α) (domain sign α) T.input
  /-- The late comparisons for an individual path.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:34–42,73–77. -/
  coverageThreshold : RateThreshold m
  /-- A later start can be chosen on this very path.
  Source: 03-separation.tex:106–112 and 04-calculus.tex:73–77. -/
  coverage_ready : ∀ᶠ u in atTop, coverageThreshold.Ready T.path u
  /-- The requested label reaches its own side on the ready interval.
  Source: 03-separation.tex:91–119 and 04-calculus.tex:46–77,569–586. -/
  requested_band : ∀ sign (j : Fin m) (α : Space j.val),
    (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
      T.admittedRegion coverageThreshold sign j .band ⊆ domain sign ⟨j.castSucc, α⟩
  lift : Bool → Fin m → Tag
  root_lifts : lift true C.firstBand = lift false C.firstBand
  raw_lift : ∀ sign (j : Fin m) (α : Space j.val),
    (raw sign ⟨j.castSucc, α⟩).lift = lift sign j
  background : ∀ sign j l, LiftedEvaluation (C.background sign j l)
    (T.geometry.room sign j).domain T.input
  logarithm : ∀ sign j l, LiftedEvaluation (C.logarithm sign j l)
    (T.geometry.room sign j).domain T.input
  background_lift : ∀ sign j l, (background sign j l).lift = lift sign j
  logarithm_lift : ∀ sign j l, (logarithm sign j l).lift = lift sign j
  background_identity : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
    (background sign j l).jet [] z = (T.geometry.determination sign j).background z l
  logarithm_identity : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
    (logarithm sign j l).jet [] z = (T.geometry.determination sign j).logarithm l z
  backgroundRawDomain : Fin m → Bool → PacketLabel m → Set ℂ
  /-- Background raws use open domains for their local smooth packet formulas.
  The openness is the standard open-domain convention for local smooth or analytic functions.
  Source: 03-separation.tex:115–130; 04-calculus.tex:95–100,343–346. -/
  backgroundRawDomain_open : ∀ l sign α, IsOpen (backgroundRawDomain l sign α)
  backgroundRaw : ∀ l sign α, LiftedEvaluation ((C.backgroundAtlas l).raw sign α)
    (backgroundRawDomain l sign α) T.input
  backgroundRaw_lift : ∀ l sign (j : Fin m) (α : Space j.val),
    (backgroundRaw l sign ⟨j.castSucc, α⟩).lift = lift sign j
  /-- One retained terminal determination for each sign.
  Source: 03-separation.tex:106–109;04-calculus.tex:90–109,141–158. -/
  terminalLift : Bool → Tag
  /-- Every terminal main raw atom uses that determination.
  Source: 04-calculus.tex:90–109,245–313. -/
  raw_terminal_lift : ∀ sign (ν : Space m),
    (raw sign (PacketLabel.leaf m ν)).lift = terminalLift sign
  /-- Every terminal background raw atom uses the same determination.
  Source: 03-separation.tex:106–109,132–147;04-calculus.tex:337–354. -/
  backgroundRaw_terminal_lift : ∀ l sign (ν : Space m),
    (backgroundRaw l sign (PacketLabel.leaf m ν)).lift = terminalLift sign
  background_zero_prefix : ∀ l sign (j : Fin m),
    (T.geometry.room sign j).domain ⊆ backgroundRawDomain l sign ⟨j.castSucc, 0⟩
  background_zero_value : ∀ l sign (j : Fin m) word z,
    z ∈ (T.geometry.room sign j).domain →
      (backgroundRaw l sign ⟨j.castSucc, 0⟩).jet word z = (background sign j l).jet word z
  /-- Main and background labels use their own band and the preceding
  fringe. Ordinary terminal coefficients may be read at any owner.
  Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,128–158,1068–1076. -/
  requested_domains : ∀ u ∈ R.domainUses, u.Owned →
    let region := T.admittedRegion coverageThreshold u.sign u.owner u.region
    match u.backgroundNode with
    | none => region ⊆ domain u.sign u.label
    | some l => region ⊆ backgroundRawDomain l u.sign u.label
  cutoffDomain : C.Cutoff → Set ℂ
  cutoff : ∀ c, LiftedEvaluation (C.cutoff c) (cutoffDomain c) T.input

namespace PacketEvaluation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

def rawValue (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : ℂ → ℂ :=
  (E.raw sign α).jet []

/-- Only the current band's extracted shift appears in a transition. -/
def transitionRemainder (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : Finset ℝ) : ℂ → ℂ := fun z =>
  E.rawValue sign ⟨j.castSucc, α⟩ z - ∑ a ∈ terms,
    Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
      E.rawValue sign (PacketLabel.child j α a) z

end PacketEvaluation

/-- The part of an evaluation fixed by the retained determinations of a test:
the lifts, the band backgrounds and logarithms (equal to the test's own band
determinations) and the cutoffs. The packet's raw labels and the raws of its
background packets are local functions of the independent inputs whose
formula, lifted branches and cutoffs are the same on tests with the same
retained determinations, so the packet evaluates them along every such test
itself.
Source: 03-separation.tex:78–86,106–109; 04-calculus.tex:93–96,108–122,141–158. -/
structure PacketFlagEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) where
  lift : Bool → Fin m → Tag
  root_lifts : lift true C.firstBand = lift false C.firstBand
  background : ∀ sign j l, LiftedEvaluation (C.background sign j l)
    (T.geometry.room sign j).domain T.input
  logarithm : ∀ sign j l, LiftedEvaluation (C.logarithm sign j l)
    (T.geometry.room sign j).domain T.input
  background_lift : ∀ sign j l, (background sign j l).lift = lift sign j
  logarithm_lift : ∀ sign j l, (logarithm sign j l).lift = lift sign j
  background_identity : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
    (background sign j l).jet [] z = (T.geometry.determination sign j).background z l
  logarithm_identity : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
    (logarithm sign j l).jet [] z = (T.geometry.determination sign j).logarithm l z
  cutoffDomain : C.Cutoff → Set ℂ
  cutoff : ∀ c, LiftedEvaluation (C.cutoff c) (cutoffDomain c) T.input

/-- An evaluation of the packet's own raw atlas and of the raws of its
background packets along a test, at the lifts of a given flag evaluation.
See 04-calculus.tex:95–109,141–158,223–241. -/
structure PacketRawEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketFlagEvaluation C T) where
  domain : Bool → PacketLabel m → Set ℂ
  domain_open : ∀ sign α, IsOpen (domain sign α)
  raw : ∀ sign α, LiftedEvaluation (C.raw sign α) (domain sign α) T.input
  /-- The late comparisons for an individual path.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:34–42,73–77. -/
  coverageThreshold : RateThreshold m
  /-- A later start can be chosen on this very path.
  Source: 03-separation.tex:106–112 and 04-calculus.tex:73–77. -/
  coverage_ready : ∀ᶠ u in atTop, coverageThreshold.Ready T.path u
  /-- The requested label reaches its own side on the ready interval.
  Source: 03-separation.tex:91–119 and 04-calculus.tex:46–77,569–586. -/
  requested_band : ∀ sign (j : Fin m) (α : Space j.val),
    (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
      T.admittedRegion coverageThreshold sign j .band ⊆ domain sign ⟨j.castSucc, α⟩
  raw_lift : ∀ sign (j : Fin m) (α : Space j.val),
    (raw sign ⟨j.castSucc, α⟩).lift = E.lift sign j
  backgroundRawDomain : Fin m → Bool → PacketLabel m → Set ℂ
  /-- Background raws use open domains for their local smooth packet formulas.
  The openness is the standard open-domain convention for local smooth or analytic functions.
  Source: 03-separation.tex:115–130; 04-calculus.tex:95–100,343–346. -/
  backgroundRawDomain_open : ∀ l sign α, IsOpen (backgroundRawDomain l sign α)
  backgroundRaw : ∀ l sign α, LiftedEvaluation ((C.backgroundAtlas l).raw sign α)
    (backgroundRawDomain l sign α) T.input
  backgroundRaw_lift : ∀ l sign (j : Fin m) (α : Space j.val),
    (backgroundRaw l sign ⟨j.castSucc, α⟩).lift = E.lift sign j
  /-- The raw part retains one terminal determination for each sign.
  Source: 03-separation.tex:106–109;04-calculus.tex:90–109,141–158. -/
  terminalLift : Bool → Tag
  /-- Every terminal main raw atom uses that determination.
  Source: 04-calculus.tex:90–109,245–313. -/
  raw_terminal_lift : ∀ sign (ν : Space m),
    (raw sign (PacketLabel.leaf m ν)).lift = terminalLift sign
  /-- Every terminal background raw atom uses the same determination.
  Source: 03-separation.tex:106–109,132–147;04-calculus.tex:337–354. -/
  backgroundRaw_terminal_lift : ∀ l sign (ν : Space m),
    (backgroundRaw l sign (PacketLabel.leaf m ν)).lift = terminalLift sign
  background_zero_prefix : ∀ l sign (j : Fin m),
    (T.geometry.room sign j).domain ⊆ backgroundRawDomain l sign ⟨j.castSucc, 0⟩
  background_zero_value : ∀ l sign (j : Fin m) word z,
    z ∈ (T.geometry.room sign j).domain →
      (backgroundRaw l sign ⟨j.castSucc, 0⟩).jet word z = (E.background sign j l).jet word z
  /-- Main and background labels use their own band and the preceding
  fringe. Ordinary terminal coefficients may be read at any owner.
  Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,128–158,1068–1076. -/
  requested_domains : ∀ u ∈ R.domainUses, u.Owned →
    let region := T.admittedRegion coverageThreshold u.sign u.owner u.region
    match u.backgroundNode with
    | none => region ⊆ domain u.sign u.label
    | some l => region ⊆ backgroundRawDomain l u.sign u.label

namespace PacketEvaluation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The retained determinations of an evaluation. -/
def flag (E : PacketEvaluation C T) : PacketFlagEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- The raws evaluated by an evaluation.
See 04-calculus.tex:95–109,141–158,223–241. -/
def rawPart (E : PacketEvaluation C T) : PacketRawEvaluation E.flag where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  raw_lift := E.raw_lift
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := E.requested_domains

end PacketEvaluation

namespace PacketFlagEvaluation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A flag evaluation together with a raw evaluation at its lifts is an
evaluation; its retained determinations are the given ones.
See 04-calculus.tex:95–109,141–158,223–241. -/
def extend (E : PacketFlagEvaluation C T) (X : PacketRawEvaluation E) :
    PacketEvaluation C T where
  domain := X.domain
  domain_open := X.domain_open
  raw := X.raw
  coverageThreshold := X.coverageThreshold
  coverage_ready := X.coverage_ready
  requested_band := X.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := X.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := X.backgroundRawDomain
  backgroundRawDomain_open := X.backgroundRawDomain_open
  backgroundRaw := X.backgroundRaw
  backgroundRaw_lift := X.backgroundRaw_lift
  terminalLift := X.terminalLift
  raw_terminal_lift := X.raw_terminal_lift
  backgroundRaw_terminal_lift := X.backgroundRaw_terminal_lift
  background_zero_prefix := X.background_zero_prefix
  background_zero_value := X.background_zero_value
  requested_domains := X.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

theorem extend_flag (E : PacketFlagEvaluation C T) (X : PacketRawEvaluation E) :
    (E.extend X).flag = E := rfl

theorem flag_extend_rawPart (E : PacketEvaluation C T) : E.flag.extend E.rawPart = E := rfl

end PacketFlagEvaluation

end Hilbert16.Blueprint

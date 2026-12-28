import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Numerical comparison tails for all members

The ready filter of a family reads clock-free levels past each member's own start and past the family's own
clock positions (the same filter as `Hilbert16.Separation.readyFilter`): a common far threshold is a threshold in
the rate and gap inequalities, and the estimates hold on each full forward domain once those hold.
Source: 03-separation.tex:91–112,1335–1407; 04-calculus.tex:40–43,59–68.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A threshold uses only comparison expressions of the family's own threshold.
Source: 03-separation.tex:91–112; 04-calculus.tex:36–52. -/
def familyGate {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1

/-- The positions which the family's own anchor-clock comparisons state at a member: past the
member's anchor by the value of each clock comparison of the family's threshold. The values are
fixed with the family. -/
def OwnClockReady {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (i : ι) (u : ℝ) : Prop :=
  ∀ e ∈ A.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
    (A.test i).path.anchor + e.2 ≤ u

/-- A threshold whose comparisons are clock-free or anchor clocks asking no more than a clock
comparison of the family's own threshold. -/
def ClockWithin {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, e.1.ClockFree ∨ (e.1 = RateExpression.sinceAnchor ∧
    ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor ∧ e.2 ≤ t.2)

/-- Eventually along `readyFilter A`: for every member and every time past the member's own start
and the family's own clock positions at which one clock-free threshold over the family's own
expressions is ready. A common far threshold is a threshold in the rate and gap inequalities, and
the estimates hold on each full forward domain once those hold (04-calculus.tex:59–68); the anchor
clock enters only at the fixed values of the family's own threshold, never at every level.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:40–43,59–68. -/
def readyFilter {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    Filter (ι × ℝ) :=
  ⨅ (H : RateThreshold m) (_ : familyGate A H) (_ : H.ClockFree),
    𝓟 {x | (A.test x.1).geometry.commonStart < x.2 ∧ OwnClockReady A x.1 x.2 ∧
      H.Ready (A.test x.1).path x.2}

/-- A set belongs to the ready filter once it holds past the starts and the own clock positions
wherever one gated clock-free threshold is ready. -/
theorem readyFilter_mem_of {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hfree : H.ClockFree) {X : Set (ι × ℝ)}
    (hX : ∀ i u, (A.test i).geometry.commonStart < u → OwnClockReady A i u →
      H.Ready (A.test i).path u → (i, u) ∈ X) :
    X ∈ readyFilter A := by
  refine mem_iInf_of_mem H (mem_iInf_of_mem hgate (mem_iInf_of_mem hfree ?_))
  rw [mem_principal]
  rintro ⟨i, u⟩ ⟨h₁, h₂, h₃⟩
  exact hX i u h₁ h₂ h₃

/-- The empty threshold is gated and clock-free. -/
theorem familyGate_nil {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : familyGate A (⟨[]⟩ : RateThreshold m) := by
  intro e he
  simp at he

theorem clockFree_nil : (⟨[]⟩ : RateThreshold m).ClockFree := by
  intro e he
  simp at he

/-- A single clock-free comparison is a clock-free threshold. -/
theorem clockFree_singleton {e : RateExpression m × ℝ} (h : e.1.ClockFree) :
    (⟨[e]⟩ : RateThreshold m).ClockFree := by
  intro e' he'
  rw [List.mem_singleton.mp he']
  exact h

/-- Along the ready filter the time is past each member's own start. -/
theorem readyFilter_start {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∀ᶠ x in readyFilter A, (A.test x.1).geometry.commonStart < x.2 :=
  readyFilter_mem_of A ⟨[]⟩ (familyGate_nil A) clockFree_nil (fun _ _ h _ _ => h)

/-- Along the ready filter the time is past the family's own clock positions. -/
theorem readyFilter_ownClock {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∀ᶠ x in readyFilter A, OwnClockReady A x.1 x.2 :=
  readyFilter_mem_of A ⟨[]⟩ (familyGate_nil A) clockFree_nil (fun _ _ _ h _ => h)

/-- A gated threshold whose clock comparisons ask no more than the family's own is ready along
the ready filter. -/
theorem readyFilter_ready {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hwithin : ClockWithin A H) :
    ∀ᶠ x in readyFilter A, H.Ready (A.test x.1).path x.2 := by
  classical
  let H₀ : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hgate₀ : familyGate A H₀ := fun e he => hgate e (List.mem_filter.mp he).1
  have hfree₀ : H₀.ClockFree := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  refine readyFilter_mem_of A H₀ hgate₀ hfree₀ (fun i u _ hown h₀ => ?_)
  intro e he
  rcases hwithin e he with hcf | ⟨hclock, t, ht, htclock, hle⟩
  · exact h₀ e (List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩)
  · have hpos := hown t ht htclock
    rw [hclock]
    simp only [RateExpression.eval]
    linarith

/-- A gated clock-free threshold is ready along the ready filter. -/
theorem readyFilter_ready_of_clockFree {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hfree : H.ClockFree) :
    ∀ᶠ x in readyFilter A, H.Ready (A.test x.1).path x.2 :=
  readyFilter_mem_of A H hgate hfree (fun _ _ _ _ h => h)


/-- A clock-free threshold asks no clock at all. -/
theorem ClockWithin.of_clockFree {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {H : RateThreshold m} (h : H.ClockFree) :
    ClockWithin A H :=
  fun e he => Or.inl (h e he)

/-- Concatenated thresholds keep the bound on their clock comparisons. -/
theorem ClockWithin.append {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {l₁ l₂ : List (RateExpression m × ℝ)}
    (h₁ : ClockWithin A ⟨l₁⟩) (h₂ : ClockWithin A ⟨l₂⟩) : ClockWithin A ⟨l₁ ++ l₂⟩ := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

/-- A single clock-free comparison asks no clock. -/
theorem ClockWithin.singleton {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {e : RateExpression m × ℝ} (h : e.1.ClockFree) :
    ClockWithin A ⟨[e]⟩ :=
  ClockWithin.of_clockFree (clockFree_singleton h)

/-- The family's own threshold is ready along the ready filter when its expressions are clock-free
or the anchor clock. -/
theorem clockWithin_own {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) :
    ClockWithin A A.threshold := by
  intro e he
  rcases split e he with hcf | hcl
  · exact Or.inl hcf
  · exact Or.inr ⟨hcl, e, he, hcl, le_rfl⟩

/-- The set of the ready filter at one gated clock-free threshold: past the member's start and
the family's own clock positions, where the threshold is ready. -/
def readySet {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Set (ι × ℝ) :=
  {x | (A.test x.1).geometry.commonStart < x.2 ∧ OwnClockReady A x.1 x.2 ∧
    H.Ready (A.test x.1).path x.2}

/-- Membership in the ready filter, unwound: a set is a member exactly when, past the starts and
the family's own clock positions, some gated clock-free threshold's readiness forces it. The gated
clock-free thresholds are directed under concatenation of comparison lists.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:59–68. -/
theorem mem_readyFilter_iff {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {T : Set (ι × ℝ)} :
    T ∈ readyFilter A ↔
      ∃ H : RateThreshold m, familyGate A H ∧ H.ClockFree ∧
        ∀ i u, (A.test i).geometry.commonStart < u → OwnClockReady A i u →
          H.Ready (A.test i).path u → (i, u) ∈ T := by
  have heq : readyFilter A =
      ⨅ H : {H : RateThreshold m // familyGate A H ∧ H.ClockFree}, 𝓟 (readySet A H.1) := by
    simp only [readyFilter, readySet, iInf_subtype, iInf_and]
  have hne : Nonempty {H : RateThreshold m // familyGate A H ∧ H.ClockFree} :=
    ⟨⟨⟨[]⟩, familyGate_nil A, clockFree_nil⟩⟩
  have hdir : Directed (· ≥ ·) (fun H : {H : RateThreshold m // familyGate A H ∧ H.ClockFree} =>
      𝓟 (readySet A H.1)) := by
    rintro ⟨H₁, h₁, f₁⟩ ⟨H₂, h₂, f₂⟩
    refine ⟨⟨⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      exact (List.mem_append.mp he).elim (h₁ e) (h₂ e)
    · intro e he
      exact (List.mem_append.mp he).elim (f₁ e) (f₂ e)
    · refine principal_mono.mpr ?_
      rintro x ⟨hs, ho, hx⟩
      exact ⟨hs, ho, fun e he => hx e (List.mem_append_left _ he)⟩
    · refine principal_mono.mpr ?_
      rintro x ⟨hs, ho, hx⟩
      exact ⟨hs, ho, fun e he => hx e (List.mem_append_right _ he)⟩
  rw [heq, mem_iInf_of_directed hdir]
  constructor
  · rintro ⟨⟨H, hgate, hfree⟩, hT⟩
    refine ⟨H, hgate, hfree, fun i u hs ho hu => ?_⟩
    exact hT ⟨hs, ho, hu⟩
  · rintro ⟨H, hgate, hfree, hP⟩
    refine ⟨⟨H, hgate, hfree⟩, ?_⟩
    rintro ⟨i, u⟩ ⟨hs, ho, hu⟩
    exact hP i u hs ho hu

/-- Eventually along the ready filter means: one gated threshold whose clock comparisons ask no
more than the family's own, whose readiness past each member's start gives the statement.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:59–68. -/
theorem eventually_readyFilter_iff {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (P : ι × ℝ → Prop) :
    (∀ᶠ x in readyFilter A, P x) ↔
      ∃ H : RateThreshold m, familyGate A H ∧ ClockWithin A H ∧
        ∀ i u, (A.test i).geometry.commonStart < u → H.Ready (A.test i).path u → P (i, u) := by
  classical
  constructor
  · intro h
    obtain ⟨H₀, hgate₀, hfree₀, hP⟩ := (mem_readyFilter_iff A).mp h
    let own : List (RateExpression m × ℝ) :=
      A.threshold.comparisons.filter (fun e => e.1 = RateExpression.sinceAnchor)
    refine ⟨⟨H₀.comparisons ++ own⟩, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hgate₀ e he
      · exact ⟨e, (List.mem_filter.mp he).1, rfl⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (hfree₀ e he)
      · have hc : e.1 = RateExpression.sinceAnchor := of_decide_eq_true (List.mem_filter.mp he).2
        exact Or.inr ⟨hc, e, (List.mem_filter.mp he).1, hc, le_rfl⟩
    · intro i u hs hu
      refine hP i u hs ?_ (fun e he => hu e (List.mem_append_left _ he))
      intro e he hc
      have h := hu e (List.mem_append_right _ (List.mem_filter.mpr ⟨he, decide_eq_true hc⟩))
      rw [hc] at h
      simp only [RateExpression.eval] at h
      linarith
  · rintro ⟨H, hgate, hwithin, hP⟩
    filter_upwards [readyFilter_start A, readyFilter_ready A H hgate hwithin] with x hs hx
    exact hP x.1 x.2 hs hx

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

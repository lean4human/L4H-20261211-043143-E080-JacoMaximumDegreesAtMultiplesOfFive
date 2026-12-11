import Mathlib

/-- The first open problem on page eleven of the original Jaco graph preprint. -/
def wishpool_target_prop : Prop :=
  let endpoints : ℕ → Array ℕ :=
    Nat.rec ((Array.empty : Array ℕ).push 0) fun n table =>
      let label := n + 1
      let indegree := ((Finset.range label).filter fun i => 1 ≤ i ∧ label ≤ table[i]!).card
      table.push (2 * label - indegree)
  let rightEndpoint (i : ℕ) := (endpoints i).back!
  let adjacent (i j : ℕ) : Prop :=
    (i < j ∧ j ≤ rightEndpoint i) ∨ (j < i ∧ i ≤ rightEndpoint j)
  let graph (n : ℕ) : SimpleGraph ↑(Finset.Icc 1 n) :=
    { Adj := fun a b => adjacent a.1 b.1
      symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
      loopless := ⟨fun _ h =>
        h.elim (fun h => Nat.lt_irrefl _ h.1) (fun h => Nat.lt_irrefl _ h.1)⟩ }
  let maxDegree (n : ℕ) : ℕ :=
    letI : DecidableRel (graph n).Adj := by
      intro a b
      change Decidable
        ((a.1 < b.1 ∧ b.1 ≤ (endpoints a.1).back!) ∨
          (b.1 < a.1 ∧ a.1 ≤ (endpoints b.1).back!))
      infer_instance
    (graph n).maxDegree
  ∃ (start : ℕ → ℕ) (b : ℕ),
    start 0 = 1 ∧ start 1 = 45 ∧ start 2 = 100 ∧
    100 ≤ b ∧ start 3 = b + 1 ∧
    (∀ q : ℕ, start q < start (q + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃! q : ℕ, start q ≤ n ∧ n < start (q + 1)) ∧
    ∀ q k : ℕ, 1 ≤ k → start q ≤ 5 * k → 5 * k < start (q + 1) →
      maxDegree (5 * k) = 3 * k + q

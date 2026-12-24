-- Elaborated by each REPL of the course's bridge right after its start (WARM): the first `exact?`,
-- `apply?` or `rw?` of a process builds its index of Mathlib (10 to 25 s); here, before anyone waits.
example (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 := by exact?
example (x : ℕ) : x ≤ x + 1 := by apply?
example (a b : ℕ) : a + b = b + a := by rw?

package data_test

import (
	"fmt"
	"testing"
	"time"

	"github.com/restic/restic/internal/data"
)

func snapIDs(snaps data.Snapshots) []string {
	ids := make([]string, len(snaps))
	for i, s := range snaps {
		ids[i] = s.Hostname
	}
	return ids
}

func TestLeanAudit_MixedTimezoneKeepDaily(t *testing.T) {
	plus2 := time.FixedZone("UTC+2", 2*3600)
	snaps := data.Snapshots{
		{Hostname: "s0_dec29_0100+02", Time: time.Date(2026, 12, 29, 1, 0, 0, 0, plus2)},
		{Hostname: "s1_dec28_2230+00", Time: time.Date(2026, 12, 28, 22, 30, 0, 0, time.UTC)},
		{Hostname: "s2_dec29_0015+02", Time: time.Date(2026, 12, 29, 0, 15, 0, 0, plus2)},
		{Hostname: "s3_dec27_1200+00", Time: time.Date(2026, 12, 27, 12, 0, 0, 0, time.UTC)},
	}
	keep, remove, reasons := data.ApplyPolicy(snaps, data.ExpirePolicy{Daily: 3})
	t.Logf("keep:   %v", snapIDs(keep))
	t.Logf("remove: %v", snapIDs(remove))
	for _, r := range reasons {
		t.Logf("  reason %s (%s): %v", r.Snapshot.Hostname, r.Snapshot.Time.Format(time.RFC3339), r.Matches)
	}
	if len(remove) != 1 || remove[0].Hostname != "s3_dec27_1200+00" {
		t.Fatalf("unexpected remove set: %v", snapIDs(remove))
	}
}

func TestLeanAudit_KeepWithinDailyDeletesFuture(t *testing.T) {
	now := time.Now().UTC()
	past := now.Add(-24 * time.Hour)
	futDay := now.Add(48 * time.Hour).Truncate(24 * time.Hour)
	fut1 := futDay.Add(10 * time.Hour)
	fut2 := futDay.Add(12 * time.Hour)

	snaps := data.Snapshots{
		{Hostname: "past", Time: past},
		{Hostname: "future_10", Time: fut1},
		{Hostname: "future_12", Time: fut2},
	}
	keep, remove, _ := data.ApplyPolicy(snaps, data.ExpirePolicy{WithinDaily: data.Duration{Days: 7}})
	t.Logf("now:    %s", now.Format(time.RFC3339))
	t.Logf("keep:   %v", snapIDs(keep))
	t.Logf("remove: %v", snapIDs(remove))
	if len(remove) != 1 || remove[0].Hostname != "future_10" || !remove[0].Time.After(now) {
		t.Fatalf("unexpected remove set: %v", snapIDs(remove))
	}
}

func TestLeanAudit_KeepWithinDailyFutureEvictsPast(t *testing.T) {
	now := time.Now().UTC()
	pastDay := now.Add(-24 * time.Hour)
	pastSameDay := now.Add(-10 * time.Minute)
	futSameDay := now.Add(10 * time.Minute)
	if pastSameDay.Day() != futSameDay.Day() {
		t.Skip("too close to UTC midnight for same-day ±10m test")
	}

	snaps := data.Snapshots{
		{Hostname: "past_prev_day", Time: pastDay},
		{Hostname: "past_same_day", Time: pastSameDay},
		{Hostname: "future_same_day", Time: futSameDay},
	}
	keep, remove, _ := data.ApplyPolicy(snaps, data.ExpirePolicy{WithinDaily: data.Duration{Days: 7}})
	t.Logf("now:    %s", now.Format(time.RFC3339))
	t.Logf("keep:   %v", snapIDs(keep))
	t.Logf("remove: %v", snapIDs(remove))
	if len(remove) != 1 || remove[0].Hostname != "past_same_day" {
		t.Fatalf("unexpected remove set: %v", snapIDs(remove))
	}
}

func TestLeanAudit_AddDateNonMonotone(t *testing.T) {
	mar31 := time.Date(2026, 3, 31, 12, 0, 0, 0, time.UTC)
	apr01 := time.Date(2026, 4, 1, 12, 0, 0, 0, time.UTC)
	c1 := mar31.AddDate(0, -1, 0)
	c2 := apr01.AddDate(0, -1, 0)
	t.Logf("2026-03-31 - 1m = %s", c1.Format(time.RFC3339))
	t.Logf("2026-04-01 - 1m = %s", c2.Format(time.RFC3339))
	if !c2.Before(c1) {
		t.Fatalf("expected c2 < c1, got %v vs %v", c1, c2)
	}
}

func TestLeanAudit_DocsWorkedExample(t *testing.T) {
	parse := func(id, s string) *data.Snapshot {
		tm, err := time.Parse("2006-01-02 15:04:05", s)
		if err != nil {
			t.Fatal(err)
		}
		return &data.Snapshot{Hostname: id, Time: tm.UTC()}
	}
	snaps := data.Snapshots{
		parse("60e5c031", "2025-04-21 11:00:00"),
		parse("1dccffe9", "2025-04-22 11:00:00"),
		parse("90a5c949", "2025-04-23 11:00:00"),
		parse("79580708", "2025-04-24 11:00:00"),
		parse("8a603ddf", "2025-04-25 11:00:00"),
		parse("ae33bf10", "2025-04-25 23:00:00"),
		parse("fb8b1418", "2025-04-28 11:00:00"),
		parse("1db188b4", "2025-04-29 11:00:00"),
		parse("7baa4f28", "2025-05-01 11:00:00"),
		parse("05c48af3", "2025-05-02 11:00:00"),
		parse("ad72e262", "2025-05-02 23:00:00"),
	}
	k1, _, _ := data.ApplyPolicy(snaps, data.ExpirePolicy{Daily: 5})
	got1 := fmt.Sprint(snapIDs(k1))
	want1 := "[ad72e262 7baa4f28 1db188b4 fb8b1418 ae33bf10]"
	if got1 != want1 {
		t.Fatalf("keep-daily 5: got %s want %s", got1, want1)
	}
	k2, _, _ := data.ApplyPolicy(snaps, data.ExpirePolicy{WithinDaily: data.Duration{Days: 7}})
	got2 := fmt.Sprint(snapIDs(k2))
	want2 := "[ad72e262 7baa4f28 1db188b4 fb8b1418]"
	if got2 != want2 {
		t.Fatalf("keep-within-daily 7d: got %s want %s", got2, want2)
	}
}

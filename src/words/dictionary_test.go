package words

import (
	"os"
	"path/filepath"
	"regexp"
	"testing"
)

// TestDictionary looks for each word of the language in the word lists in docs/. Those hold more, since a word stands there before it is built.
func TestDictionary(t *testing.T) {
	pages, err := filepath.Glob("../../docs/*.md")
	if err != nil {
		t.Fatal(err)
	}
	listed := map[string]bool{}
	for _, page := range pages {
		// The specification names each word too, and says less of it.
		if filepath.Base(page) == "spec.md" {
			continue
		}
		text, err := os.ReadFile(page)
		if err != nil {
			t.Fatal(err)
		}
		for _, row := range regexp.MustCompile("(?m)^\\| `([A-Za-z]+)` \\|").FindAllStringSubmatch(string(text), -1) {
			listed[row[1]] = true
		}
	}
	letters := regexp.MustCompile(`^[A-Za-z]+$`)
	for _, row := range Table() {
		if letters.MatchString(row.Word) && !listed[row.Word] {
			t.Errorf("no word list in docs/ has %s", row.Word)
		}
	}
}
